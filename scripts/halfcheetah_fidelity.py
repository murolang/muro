#!/usr/bin/env python3
"""MuJoCo 4.2.0 / Gymnasium 1.4.0 HalfCheetah-v5 fidelity harness for examples/rl_halfcheetah.muro.

Compares real MuJoCo HalfCheetah-v5 rollouts against:
  1. The exact MuJoCo-faithful planar algorithm in float64 (--sweep, 10 rollouts x 100 steps).
  2. MuJoCo's own 1e-15 initial-state perturbation Lyapunov sensitivity baseline
     (always-on by default, or standalone via --lyapunov --skip-elixir).
  3. A fixed-point precision sweep across Q16, Q20, Q24, Q28, Q32, Q40 (--sweep).
  4. The actual Muro-emitted Elixir module compiled from examples/rl_halfcheetah.muro
     across continuous random [-1, 1]^6, discrete random {-1, 0, +1}^6, and upright
     periodic running gait sequences, with full-suite Python Q40 ULP cross-checking
     on every compared 1-step transition and accumulated rollout step (skip via --skip-elixir).
  5. Optional Phase 2 formal-verification diagnostics (--phase2-diagnostics): direct
     free-space interval arithmetic expansion through 9x9 LDL^T, P4-upright rollout
     statistics, and 17x17 single-step and period-4 Jacobian norms plus nonlinear remainder.
"""

import argparse
import json
import math
import os
import subprocess
import tempfile
import time
import numpy as np
import gymnasium as gym
import mujoco


P4_UPRIGHT_OFFS = [1, 2, 1, 3, 3, 0]
P4_UPRIGHT_WIDS = [1, 1, 2, 3, 3, 3]
P4_UPRIGHT_LO = [0, -1, -1, -1, -1, 0]
P4_UPRIGHT_HI = [1, 0, 1, 1, 1, 1]


def p4_upright_action_int(step_idx):
    phi = step_idx % 4
    return [
        P4_UPRIGHT_LO[j] if ((phi + P4_UPRIGHT_OFFS[j]) % 4) < P4_UPRIGHT_WIDS[j] else P4_UPRIGHT_HI[j]
        for j in range(6)
    ]


class HalfCheetahFloat64:
    """Exact 2D planar float64 formulation of Gymnasium HalfCheetah-v5."""

    def __init__(self, m):
        self.h = float(m.opt.timestep)
        self.frame_skip = 5
        self.grav_up = float(-m.opt.gravity[2])
        self.mu = float(m.geom_friction[1, 0])
        self.cap_r = float(m.geom_size[1, 0])
        self.dmin = 1e-4
        self.dmax = 0.8
        self.ddiff = self.dmax - self.dmin
        self.K = 1.0 / ((self.dmax ** 2) * (0.02 ** 2))
        self.B = 2.0 / (self.dmax * 0.02)
        self.w_con = 0.01
        self.w_lim = 0.03
        self.ctrl_w = 0.1
        self.inv_dt = 1.0 / (self.h * self.frame_skip)

        self.mass = [float(m.body_mass[b]) for b in range(1, 8)]
        self.Iyy = []
        for b in range(1, 8):
            R = np.zeros(9)
            mujoco.mju_quat2Mat(R, m.body_iquat[b])
            R = R.reshape(3, 3)
            self.Iyy.append(float((R @ np.diag(m.body_inertia[b]) @ R.T)[1, 1]))
        self.body_pos = [(float(m.body_pos[b, 0]), float(m.body_pos[b, 2])) for b in range(1, 8)]
        self.body_ipos = [(float(m.body_ipos[b, 0]), float(m.body_ipos[b, 2])) for b in range(1, 8)]
        self.diagA = [
            2.0 * (self.mu ** 2) * (1.0 + self.mu ** 2) * float(m.body_invweight0[b, 0])
            for b in range(1, 8)
        ]
        self.dof_invw0 = [float(m.dof_invweight0[j]) for j in range(9)]
        self.damping = [float(m.dof_damping[j]) for j in range(9)]
        self.armature = [float(m.dof_armature[j]) for j in range(9)]
        self.stiffness = [float(m.jnt_stiffness[j]) for j in range(9)]
        self.jnt_range = [(float(m.jnt_range[j, 0]), float(m.jnt_range[j, 1])) for j in range(9)]
        self.gear = [float(m.actuator_gear[a, 0]) for a in range(6)]
        self.capsules = []
        for g in range(1, 9):
            b = int(m.geom_bodyid[g]) - 1
            pos = m.geom_pos[g]
            R = np.zeros(9)
            mujoco.mju_quat2Mat(R, m.geom_quat[g])
            R = R.reshape(3, 3)
            hl = float(m.geom_size[g, 1])
            p1 = pos + hl * R[:, 2]
            p2 = pos - hl * R[:, 2]
            self.capsules.append((b, (float(p1[0]), float(p1[2])), (float(p2[0]), float(p2[2]))))

    def _imp(self, ap, width):
        if ap >= width:
            return self.dmax
        if ap <= 0.0:
            return self.dmin
        x = ap / width
        y = 2.0 * x * x if x <= 0.5 else 1.0 - 2.0 * ((1.0 - x) ** 2)
        return self.dmin + y * self.ddiff

    def _point_jac(self, b, px, pz, bx, bz):
        jx = np.zeros(9)
        jz = np.zeros(9)
        jx[0] = 1.0
        jz[1] = 1.0
        chains = [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6]]
        for k in chains[b]:
            j = 2 if k == 0 else k + 2
            jx[j] = pz - bz[k]
            jz[j] = bx[k] - px
        return jx, jz

    def _body_jth(self, b):
        jth = np.zeros(9)
        chains = [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6]]
        for k in chains[b]:
            j = 2 if k == 0 else k + 2
            jth[j] = 1.0
        return jth

    def substep(self, qpos, qvel, ctrl, newton_iters=10, ls_iters=10):
        bx = np.zeros(7); bz = np.zeros(7)
        th = np.zeros(7); cth = np.zeros(7); sth = np.zeros(7)
        cx = np.zeros(7); cz = np.zeros(7)
        parents = [-1, 0, 1, 2, 0, 4, 5]
        q_idx = [2, 3, 4, 5, 6, 7, 8]
        for b in range(7):
            lx, lz = self.body_pos[b]
            ix, iz = self.body_ipos[b]
            if b == 0:
                bx[0] = qpos[0] + lx
                bz[0] = qpos[1] + lz
                th[0] = qpos[2]
            else:
                p = parents[b]
                bx[b] = bx[p] + cth[p] * lx + sth[p] * lz
                bz[b] = bz[p] - sth[p] * lx + cth[p] * lz
                th[b] = th[p] + qpos[q_idx[b]]
            cth[b] = math.cos(th[b])
            sth[b] = math.sin(th[b])
            cx[b] = bx[b] + cth[b] * ix + sth[b] * iz
            cz[b] = bz[b] - sth[b] * ix + cth[b] * iz

        M = np.diag(self.armature)
        for b in range(7):
            jx, jz = self._point_jac(b, cx[b], cz[b], bx, bz)
            jth = self._body_jth(b)
            M += self.mass[b] * (np.outer(jx, jx) + np.outer(jz, jz)) + self.Iyy[b] * np.outer(jth, jth)

        w = np.zeros(7); axo = np.zeros(7); azo = np.zeros(7)
        bias = np.zeros(9)
        for b in range(7):
            if b == 0:
                w[0] = qvel[2]; axo[0] = 0.0; azo[0] = self.grav_up
            else:
                p = parents[b]
                w[b] = w[p] + qvel[q_idx[b]]
                axo[b] = axo[p] - (w[p] ** 2) * (bx[b] - bx[p])
                azo[b] = azo[p] - (w[p] ** 2) * (bz[b] - bz[p])
            axc = axo[b] - (w[b] ** 2) * (cx[b] - bx[b])
            azc = azo[b] - (w[b] ** 2) * (cz[b] - bz[b])
            jx, jz = self._point_jac(b, cx[b], cz[b], bx, bz)
            bias += self.mass[b] * (axc * jx + azc * jz)

        u = np.clip(ctrl, -1.0, 1.0)
        qfrc_smooth = -bias.copy()
        for j in range(3, 9):
            qfrc_smooth[j] += self.gear[j - 3] * u[j - 3] - self.stiffness[j] * qpos[j] - self.damping[j] * qvel[j]

        qacc_smooth = np.linalg.solve(M, qfrc_smooth)
        rows = []
        for j in range(3, 9):
            lo, hi = self.jnt_range[j]
            dlo = qpos[j] - lo
            dhi = hi - qpos[j]
            if dlo < 0.0:
                imp = self._imp(-dlo, self.w_lim)
                D = 1.0 / (((1.0 - imp) / imp) * self.dof_invw0[j])
                J = np.zeros(9); J[j] = 1.0
                rows.append((J, D, -self.B * qvel[j] - self.K * imp * dlo))
            elif dhi < 0.0:
                imp = self._imp(-dhi, self.w_lim)
                D = 1.0 / (((1.0 - imp) / imp) * self.dof_invw0[j])
                J = np.zeros(9); J[j] = -1.0
                rows.append((J, D, self.B * qvel[j] - self.K * imp * dhi))

        for b, (x1, z1), (x2, z2) in self.capsules:
            for lx, lz in [(x1, z1), (x2, z2)]:
                px = bx[b] + cth[b] * lx + sth[b] * lz
                pz = bz[b] - sth[b] * lx + cth[b] * lz
                dist = pz - self.cap_r
                if dist < 0.0:
                    imp = self._imp(-dist, self.w_con)
                    D = 1.0 / (((1.0 - imp) / imp) * self.diagA[b])
                    kimpd = self.K * imp * dist
                    jx, jn = self._point_jac(b, px, 0.5 * dist, bx, bz)
                    j0 = jn - self.mu * jx
                    j1 = jn + self.mu * jx
                    rows.append((j0, D, -self.B * float(np.dot(j0, qvel)) - kimpd))
                    rows.append((j1, D, -self.B * float(np.dot(j1, qvel)) - kimpd))
                    rows.append((jn, 2.0 * D, -self.B * float(np.dot(jn, qvel)) - kimpd))

        qfrc_con = np.zeros(9)
        if rows:
            qacc = qacc_smooth.copy()
            for _ in range(newton_iters):
                g = M @ (qacc - qacc_smooth)
                H = M.copy()
                for J, D, aref in rows:
                    r = float(np.dot(J, qacc)) - aref
                    if r < 0.0:
                        g += (D * r) * J
                        H += D * np.outer(J, J)
                if np.max(np.abs(g)) < 1e-12:
                    break
                da = np.linalg.solve(H, -g)
                dMd = float(da @ (M @ da))
                dMa = float(da @ (M @ (qacc - qacc_smooth)))
                res = [(D, float(np.dot(J, qacc)) - aref, float(np.dot(J, da))) for J, D, aref in rows]

                def phi(a):
                    p1 = dMa + a * dMd
                    p2 = dMd
                    for D_i, r0, jda in res:
                        ra = r0 + a * jda
                        if ra < 0.0:
                            dj = D_i * jda
                            p1 += dj * ra
                            p2 += dj * jda
                    return p1, p2

                p1_1, _ = phi(1.0)
                if p1_1 <= 0.0:
                    alpha = 1.0
                else:
                    lo, hi, alpha = 0.0, 1.0, 0.5
                    for _ in range(ls_iters):
                        p1, p2 = phi(alpha)
                        if abs(p1) < 1e-15 or (hi - lo) < 1e-14:
                            break
                        if p1 < 0.0:
                            lo = alpha
                        else:
                            hi = alpha
                        mid = 0.5 * (lo + hi)
                        cand = alpha - p1 / p2 if p2 > 0.0 else mid
                        alpha = cand if (lo < cand < hi) else mid
                qacc = qacc + alpha * da
            for J, D, aref in rows:
                r = float(np.dot(J, qacc)) - aref
                if r < 0.0:
                    qfrc_con += (-D * r) * J

        M_euler = M + np.diag([self.h * d_i for d_i in self.damping])
        qacc_euler = np.linalg.solve(M_euler, qfrc_smooth + qfrc_con)
        qvel_new = qvel + self.h * qacc_euler
        qpos_new = qpos + self.h * qvel_new
        return qpos_new, qvel_new

    def step(self, qpos, qvel, ctrl):
        x0 = qpos[0]
        q, v = qpos.copy(), qvel.copy()
        for _ in range(self.frame_skip):
            q, v = self.substep(q, v, ctrl)
        rew = (q[0] - x0) * self.inv_dt - self.ctrl_w * float(np.sum(np.square(ctrl)))
        return q, v, rew


class HalfCheetahFixed:
    """Q-bit signed fixed-point reference mirroring examples/rl_halfcheetah.muro."""

    def __init__(self, m, qbits):
        self.Q = qbits
        self.S = 1 << qbits
        S = self.S
        toQ = lambda x: int(round(x * S))
        self.HALF = S >> 1
        self.HALF_PI = toQ(math.pi / 2.0)
        self.QUARTER_PI = toQ(math.pi / 4.0)
        self.INV_FAC = {k: toQ(1.0 / math.factorial(k)) for k in range(3, 12)}
        self.H = toQ(float(m.opt.timestep))
        self.frame_skip = 5
        self.GRAV_UP = toQ(float(-m.opt.gravity[2]))
        self.MU = toQ(float(m.geom_friction[1, 0]))
        self.CAP_R = toQ(float(m.geom_size[1, 0]))
        self.DMIN = toQ(1e-4)
        self.DMAX = toQ(0.8)
        self.DDIFF = self.DMAX - self.DMIN
        self.K = toQ(3906.25)
        self.B = toQ(125.0)
        self.W_CON = toQ(0.01)
        self.W_LIM = toQ(0.03)
        self.CTRL_W = toQ(0.1)
        self.INV_DT = toQ(20.0)
        self.mass = [toQ(float(m.body_mass[b])) for b in range(1, 8)]
        self.Iyy = []
        for b in range(1, 8):
            R = np.zeros(9)
            mujoco.mju_quat2Mat(R, m.body_iquat[b])
            R = R.reshape(3, 3)
            self.Iyy.append(toQ(float((R @ np.diag(m.body_inertia[b]) @ R.T)[1, 1])))
        self.body_pos = [(toQ(float(m.body_pos[b, 0])), toQ(float(m.body_pos[b, 2]))) for b in range(1, 8)]
        self.body_ipos = [(toQ(float(m.body_ipos[b, 0])), toQ(float(m.body_ipos[b, 2]))) for b in range(1, 8)]
        mu_f = float(m.geom_friction[1, 0])
        self.diagA = [toQ(2.0 * mu_f * mu_f * (1.0 + mu_f * mu_f) * float(m.body_invweight0[b, 0])) for b in range(1, 8)]
        self.dof_invw0 = [toQ(float(m.dof_invweight0[j])) for j in range(9)]
        self.damping = [toQ(float(m.dof_damping[j])) for j in range(9)]
        self.hdamp = [toQ(0.01 * float(m.dof_damping[j])) for j in range(9)]
        self.armature = [toQ(float(m.dof_armature[j])) for j in range(9)]
        self.stiffness = [toQ(float(m.jnt_stiffness[j])) for j in range(9)]
        self.jnt_range = [(toQ(float(m.jnt_range[j, 0])), toQ(float(m.jnt_range[j, 1]))) for j in range(9)]
        self.gear = [toQ(float(m.actuator_gear[a, 0])) for a in range(6)]
        self.capsules = []
        for g in range(1, 9):
            b = int(m.geom_bodyid[g]) - 1
            pos = m.geom_pos[g]
            R = np.zeros(9)
            mujoco.mju_quat2Mat(R, m.geom_quat[g])
            R = R.reshape(3, 3)
            hl = float(m.geom_size[g, 1])
            p1 = pos + hl * R[:, 2]
            p2 = pos - hl * R[:, 2]
            self.capsules.append((b, (toQ(float(p1[0])), toQ(float(p1[2]))), (toQ(float(p2[0])), toQ(float(p2[2])))))

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        sg = -1 if ((a < 0) ^ (b < 0)) else 1
        return sg * ((abs(a) * abs(b)) >> self.Q)

    def div(self, a, b):
        if a == 0 or b == 0:
            return 0
        sg = -1 if ((a < 0) ^ (b < 0)) else 1
        return sg * ((abs(a) << self.Q) // abs(b))

    def half(self, a):
        return (a >> 1) if a >= 0 else -((-a) >> 1)

    def sincos(self, th):
        if th < 0:
            s, c = self.sincos(-th)
            return -s, c
        k = (th + self.QUARTER_PI) // self.HALF_PI
        r = th - k * self.HALF_PI
        x2 = self.mul(r, r); x3 = self.mul(x2, r); x4 = self.mul(x2, x2)
        x5 = self.mul(x3, x2); x6 = self.mul(x4, x2); x7 = self.mul(x5, x2)
        x8 = self.mul(x6, x2); x9 = self.mul(x7, x2); x10 = self.mul(x8, x2); x11 = self.mul(x9, x2)
        s0 = (r - self.mul(x3, self.INV_FAC[3]) + self.mul(x5, self.INV_FAC[5])
              - self.mul(x7, self.INV_FAC[7]) + self.mul(x9, self.INV_FAC[9]) - self.mul(x11, self.INV_FAC[11]))
        c0 = (self.S - self.half(x2) + self.mul(x4, self.INV_FAC[4])
              - self.mul(x6, self.INV_FAC[6]) + self.mul(x8, self.INV_FAC[8]) - self.mul(x10, self.INV_FAC[10]))
        q = k & 3
        if q == 0: return s0, c0
        if q == 1: return c0, -s0
        if q == 2: return -s0, -c0
        return -c0, s0

    def _imp(self, ap, width):
        if ap >= width: return self.DMAX
        if ap <= 0: return self.DMIN
        x = (ap << self.Q) // width
        if x <= self.HALF:
            y = ((x * x) >> self.Q) << 1
        else:
            t = self.S - x
            y = self.S - (((t * t) >> self.Q) << 1)
        return self.DMIN + ((y * self.DDIFF) >> self.Q)

    def substep(self, qpos, qvel, ctrl):
        Q = self.Q
        S = self.S
        HALF = self.HALF

        def mul(a, b):
            if a == 0 or b == 0:
                return 0
            if (a < 0) ^ (b < 0):
                return -(((-a if a < 0 else a) * (-b if b < 0 else b)) >> Q)
            return (((-a if a < 0 else a) * (-b if b < 0 else b)) >> Q)

        def div(a, b):
            if a == 0 or b == 0:
                return 0
            if (a < 0) ^ (b < 0):
                return -(((-a if a < 0 else a) << Q) // (-b if b < 0 else b))
            return (((-a if a < 0 else a) << Q) // (-b if b < 0 else b))

        def half(a):
            return (a >> 1) if a >= 0 else -((-a) >> 1)

        bx = [0] * 7; bz = [0] * 7; th = [0] * 7; cth = [0] * 7; sth = [0] * 7; cx = [0] * 7; cz = [0] * 7
        parents = (-1, 0, 1, 2, 0, 4, 5)
        q_idx = (2, 3, 4, 5, 6, 7, 8)
        chains = ((0,), (0, 1), (0, 1, 2), (0, 1, 2, 3), (0, 4), (0, 4, 5), (0, 4, 5, 6))
        chain_j = ((2,), (2, 3), (2, 3, 4), (2, 3, 4, 5), (2, 6), (2, 6, 7), (2, 6, 7, 8))
        sincos = self.sincos
        for b in range(7):
            lx, lz = self.body_pos[b]; ix, iz = self.body_ipos[b]
            if b == 0:
                bx[0] = qpos[0] + lx; bz[0] = qpos[1] + lz; th[0] = qpos[2]
            else:
                p = parents[b]
                bx[b] = bx[p] + mul(cth[p], lx) + mul(sth[p], lz)
                bz[b] = bz[p] + mul(cth[p], lz) - mul(sth[p], lx)
                th[b] = th[p] + qpos[q_idx[b]]
            sth[b], cth[b] = sincos(th[b])
            cx[b] = bx[b] + mul(cth[b], ix) + mul(sth[b], iz)
            cz[b] = bz[b] + mul(cth[b], iz) - mul(sth[b], ix)

        M = [[self.armature[i] if i == j else 0 for j in range(9)] for i in range(9)]
        for b in range(7):
            cxb = cx[b]; czb = cz[b]
            jx = [0] * 9; jz = [0] * 9
            jx[0] = S; jz[1] = S
            for k in chains[b]:
                j = 2 if k == 0 else k + 2
                jx[j] = czb - bz[k]
                jz[j] = bx[k] - cxb
            mb = self.mass[b]; ib = self.Iyy[b]
            cj = chain_j[b]
            nz = (0, 1) + cj
            jth_set = set(cj)
            for i in nz:
                wx = mul(mb, jx[i]); wz = mul(mb, jz[i])
                wt = mul(ib, S) if i in jth_set else 0
                Mi = M[i]
                for j in nz:
                    v = mul(wx, jx[j]) + mul(wz, jz[j])
                    if wt and j in jth_set:
                        v += mul(wt, S)
                    Mi[j] += v

        w = [0] * 7; axo = [0] * 7; azo = [0] * 7; bias = [0] * 9
        for b in range(7):
            if b == 0:
                w[0] = qvel[2]; axo[0] = 0; azo[0] = self.GRAV_UP
            else:
                p = parents[b]
                w[b] = w[p] + qvel[q_idx[b]]
                wp2 = mul(w[p], w[p])
                axo[b] = axo[p] - mul(wp2, bx[b] - bx[p])
                azo[b] = azo[p] - mul(wp2, bz[b] - bz[p])
            wb2 = mul(w[b], w[b])
            axc = axo[b] - mul(wb2, cx[b] - bx[b])
            azc = azo[b] - mul(wb2, cz[b] - bz[b])
            mx = mul(self.mass[b], axc); mz = mul(self.mass[b], azc)
            bias[0] += mul(mx, S)
            bias[1] += mul(mz, S)
            cxb = cx[b]; czb = cz[b]
            for k in chains[b]:
                j = 2 if k == 0 else k + 2
                bias[j] += mul(mx, czb - bz[k]) + mul(mz, bx[k] - cxb)

        qfrc_smooth = [-bias[i] for i in range(9)]
        for j in range(3, 9):
            c = ctrl[j - 3]
            u = -S if c < -S else (S if c > S else c)
            qfrc_smooth[j] = (
                mul(u, self.gear[j - 3])
                - mul(qpos[j], self.stiffness[j])
                - mul(qvel[j], self.damping[j])
                - bias[j]
            )

        def ldlt_solve9(A, rhs):
            L = [[0] * 9 for _ in range(9)]
            D = [0] * 9
            for j in range(9):
                Lj = L[j]
                s = 0
                for k in range(j):
                    ljk = Lj[k]
                    if ljk:
                        s += mul(mul(ljk, ljk), D[k])
                dj = A[j][j] - s
                D[j] = dj
                Lj[j] = S
                for i in range(j + 1, 9):
                    Li = L[i]
                    s2 = 0
                    for k in range(j):
                        lik = Li[k]; ljk = Lj[k]
                        if lik and ljk:
                            s2 += mul(mul(lik, ljk), D[k])
                    Li[j] = div(A[i][j] - s2, dj)
            y = [0] * 9
            for i in range(9):
                Li = L[i]
                s = 0
                for k in range(i):
                    lik = Li[k]; yk = y[k]
                    if lik and yk:
                        s += mul(lik, yk)
                y[i] = rhs[i] - s
            z = [div(y[i], D[i]) for i in range(9)]
            x = [0] * 9
            for i in range(8, -1, -1):
                s = 0
                for k in range(i + 1, 9):
                    lki = L[k][i]; xk = x[k]
                    if lki and xk:
                        s += mul(lki, xk)
                x[i] = z[i] - s
            return x

        def vdot(a, b):
            return (
                mul(a[0], b[0]) + mul(a[1], b[1]) + mul(a[2], b[2])
                + mul(a[3], b[3]) + mul(a[4], b[4]) + mul(a[5], b[5])
                + mul(a[6], b[6]) + mul(a[7], b[7]) + mul(a[8], b[8])
            )

        def mvec(A, v):
            return [vdot(A[i], v) for i in range(9)]

        qacc_smooth = ldlt_solve9(M, qfrc_smooth)
        rows = []
        B = self.B; K = self.K
        for j in range(3, 9):
            lo, hi = self.jnt_range[j]
            dlo = qpos[j] - lo; dhi = hi - qpos[j]
            if dlo < 0:
                imp = self._imp(-dlo, self.W_LIM)
                rN = ((((S - imp) << Q) // imp) * self.dof_invw0[j]) >> Q
                D_val = 0 if rN == 0 else ((S * S) // rN)
                J = [0] * 9; J[j] = S
                rows.append((J, D_val, -mul(qvel[j], B) - mul(mul(dlo, imp), K)))
            elif dhi < 0:
                imp = self._imp(-dhi, self.W_LIM)
                rN = ((((S - imp) << Q) // imp) * self.dof_invw0[j]) >> Q
                D_val = 0 if rN == 0 else ((S * S) // rN)
                J = [0] * 9; J[j] = -S
                rows.append((J, D_val, mul(qvel[j], B) - mul(mul(dhi, imp), K)))

        CAP_R = self.CAP_R; W_CON = self.W_CON; MU = self.MU
        for b, (x1, z1), (x2, z2) in self.capsules:
            bxb = bx[b]; bzb = bz[b]; cthb = cth[b]; sthb = sth[b]; dAb = self.diagA[b]
            for lx, lz in ((x1, z1), (x2, z2)):
                px = bxb + mul(cthb, lx) + mul(sthb, lz)
                pz = bzb + mul(cthb, lz) - mul(sthb, lx)
                dist = pz - CAP_R
                if dist < 0:
                    imp = self._imp(-dist, W_CON)
                    rN = ((((S - imp) << Q) // imp) * dAb) >> Q
                    D_val = 0 if rN == 0 else ((S * S) // rN)
                    kimpd = mul(mul(dist, imp), K)
                    hd = half(dist)
                    jx = [0] * 9; jn = [0] * 9
                    jx[0] = S; jn[1] = S
                    for k in chains[b]:
                        j = 2 if k == 0 else k + 2
                        jx[j] = hd - bz[k]
                        jn[j] = bx[k] - px
                    muJx = [mul(MU, x) for x in jx]
                    j0 = [jn[i] - muJx[i] for i in range(9)]
                    j1 = [jn[i] + muJx[i] for i in range(9)]
                    rows.append((j0, D_val, -mul(vdot(j0, qvel), B) - kimpd))
                    rows.append((j1, D_val, -mul(vdot(j1, qvel), B) - kimpd))
                    rows.append((jn, 2 * D_val, -mul(vdot(jn, qvel), B) - kimpd))

        qfrc_con = [0] * 9
        if rows:
            qacc = list(qacc_smooth)
            for _ in range(10):
                g = mvec(M, [qacc[i] - qacc_smooth[i] for i in range(9)])
                H = [list(r) for r in M]
                for J, D_val, aref in rows:
                    r = vdot(J, qacc) - aref
                    if r < 0:
                        dr = mul(D_val, r)
                        for i in range(9):
                            Ji = J[i]
                            if Ji:
                                g[i] += mul(dr, Ji)
                                wJ = mul(D_val, Ji)
                                Hi = H[i]
                                for j in range(9):
                                    Jj = J[j]
                                    if Jj:
                                        Hi[j] += mul(wJ, Jj)
                if max(abs(x) for x in g) <= 2:
                    break
                da = ldlt_solve9(H, [-x for x in g])
                dMd = vdot(da, mvec(M, da))
                dMa = vdot(da, mvec(M, [qacc[i] - qacc_smooth[i] for i in range(9)]))
                res = [(D_val, vdot(J, qacc) - aref, vdot(J, da)) for J, D_val, aref in rows]

                def phi(a):
                    p1 = dMa + mul(a, dMd); p2 = dMd
                    for D_i, r0, jda in res:
                        ra = r0 + mul(a, jda)
                        if ra < 0:
                            dj = mul(D_i, jda)
                            p1 += mul(dj, ra); p2 += mul(dj, jda)
                    return p1, p2

                p1_1, _ = phi(S)
                if p1_1 <= 0:
                    alpha = S
                else:
                    lo, hi, alpha = 0, S, HALF
                    for _ in range(10):
                        p1, p2 = phi(alpha)
                        if p1 == 0 or abs(hi - lo) <= 1:
                            break
                        if p1 < 0: lo = alpha
                        else: hi = alpha
                        mid = half(lo + hi)
                        cand = (alpha - div(p1, p2)) if p2 > 0 else mid
                        alpha = cand if (lo < cand < hi) else mid
                qacc = [qacc[i] + mul(alpha, da[i]) for i in range(9)]
            for J, D_val, aref in rows:
                r = vdot(J, qacc) - aref
                if r < 0:
                    f = -mul(D_val, r)
                    for i in range(9):
                        if J[i]:
                            qfrc_con[i] += mul(f, J[i])

        M_euler = [list(r) for r in M]
        for i in range(9):
            M_euler[i][i] += self.hdamp[i]
        qacc_euler = ldlt_solve9(M_euler, [qfrc_smooth[i] + qfrc_con[i] for i in range(9)])
        H_s = self.H
        qvel_new = [qvel[i] + mul(H_s, qacc_euler[i]) for i in range(9)]
        qpos_new = [qpos[i] + mul(H_s, qvel_new[i]) for i in range(9)]
        return qpos_new, qvel_new

    def step(self, qpos, qvel, ctrl):
        x0 = qpos[0]
        q, v = list(qpos), list(qvel)
        for _ in range(self.frame_skip):
            q, v = self.substep(q, v, ctrl)
        fwd = self.mul(q[0] - x0, self.INV_DT)
        cc = self.mul(sum(self.mul(a, a) for a in ctrl), self.CTRL_W)
        return q, v, fwd - cc


class Interval:
    """Standard float64 interval arithmetic for Phase 2 free-space box diagnostics."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = float(lo)
        self.hi = float(lo if hi is None else hi)

    def __add__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __radd__(self, other):
        return Interval(other) + self

    def __sub__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other)
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __rsub__(self, other):
        return Interval(other) - self

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __mul__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other)
        prods = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return Interval(min(prods), max(prods))

    def __rmul__(self, other):
        return Interval(other) * self

    def __truediv__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other)
        if other.lo <= 0.0 <= other.hi:
            raise ZeroDivisionError(f"division by interval crossing zero: [{other.lo}, {other.hi}]")
        return self * Interval(1.0 / other.hi, 1.0 / other.lo)

    def width(self):
        return self.hi - self.lo


def iv_sin(iv):
    a, b = iv.lo, iv.hi
    if b - a >= 2.0 * math.pi:
        return Interval(-1.0, 1.0)
    vals = [math.sin(a), math.sin(b)]
    kmin = math.ceil((a - 0.5 * math.pi) / math.pi)
    kmax = math.floor((b - 0.5 * math.pi) / math.pi)
    for k in range(kmin, kmax + 1):
        vals.append(1.0 if k % 2 == 0 else -1.0)
    return Interval(min(vals), max(vals))


def iv_cos(iv):
    a, b = iv.lo, iv.hi
    if b - a >= 2.0 * math.pi:
        return Interval(-1.0, 1.0)
    vals = [math.cos(a), math.cos(b)]
    kmin = math.ceil(a / math.pi)
    kmax = math.floor(b / math.pi)
    for k in range(kmin, kmax + 1):
        vals.append(1.0 if k % 2 == 0 else -1.0)
    return Interval(min(vals), max(vals))


def free_space_interval_step(hc64, q0, v0, ctrl, rad):
    """Propagate an axis-aligned 17D box [q0+-rad, v0+-rad] (rootx fixed) through 5 free-space substeps.

    Drops all ground contacts, joint limits, and the Newton QP solver to measure
    direct interval wrapping through CRBA mass assembly, RNE bias, and 9x9 LDL^T alone.
    """
    q_iv = [Interval(q0[i] - rad, q0[i] + rad) for i in range(9)]
    q_iv[0] = Interval(0.0)
    v_iv = [Interval(v0[i] - rad, v0[i] + rad) for i in range(9)]
    parents = (-1, 0, 1, 2, 0, 4, 5)
    q_idx = (2, 3, 4, 5, 6, 7, 8)
    chains = ((0,), (0, 1), (0, 1, 2), (0, 1, 2, 3), (0, 4), (0, 4, 5), (0, 4, 5, 6))
    u = np.clip(ctrl, -1.0, 1.0)

    for sub in range(1, hc64.frame_skip + 1):
        bx = [None] * 7; bz = [None] * 7; th = [None] * 7
        cth = [None] * 7; sth = [None] * 7; cx = [None] * 7; cz = [None] * 7
        for b in range(7):
            lx, lz = hc64.body_pos[b]
            ix, iz = hc64.body_ipos[b]
            if b == 0:
                bx[0] = q_iv[0] + lx
                bz[0] = q_iv[1] + lz
                th[0] = q_iv[2]
            else:
                p = parents[b]
                bx[b] = bx[p] + cth[p] * lx + sth[p] * lz
                bz[b] = bz[p] - sth[p] * lx + cth[p] * lz
                th[b] = th[p] + q_iv[q_idx[b]]
            cth[b] = iv_cos(th[b])
            sth[b] = iv_sin(th[b])
            cx[b] = bx[b] + cth[b] * ix + sth[b] * iz
            cz[b] = bz[b] - sth[b] * ix + cth[b] * iz

        def point_jac(b, px, pz):
            jx = [Interval(0.0)] * 9
            jz = [Interval(0.0)] * 9
            jx[0] = Interval(1.0)
            jz[1] = Interval(1.0)
            for k in chains[b]:
                j = 2 if k == 0 else k + 2
                jx[j] = pz - bz[k]
                jz[j] = bx[k] - px
            return jx, jz

        M = [[Interval(hc64.armature[i] if i == j else 0.0) for j in range(9)] for i in range(9)]
        for b in range(7):
            jx, jz = point_jac(b, cx[b], cz[b])
            jth = [0.0] * 9
            for k in chains[b]:
                jth[2 if k == 0 else k + 2] = 1.0
            mb = hc64.mass[b]
            ib = hc64.Iyy[b]
            for i in range(9):
                for j in range(9):
                    M[i][j] = M[i][j] + mb * (jx[i] * jx[j] + jz[i] * jz[j]) + ib * (jth[i] * jth[j])

        w = [None] * 7; axo = [None] * 7; azo = [None] * 7
        bias = [Interval(0.0)] * 9
        for b in range(7):
            if b == 0:
                w[0] = v_iv[2]
                axo[0] = Interval(0.0)
                azo[0] = Interval(hc64.grav_up)
            else:
                p = parents[b]
                w[b] = w[p] + v_iv[q_idx[b]]
                wp2 = w[p] * w[p]
                axo[b] = axo[p] - wp2 * (bx[b] - bx[p])
                azo[b] = azo[p] - wp2 * (bz[b] - bz[p])
            wb2 = w[b] * w[b]
            axc = axo[b] - wb2 * (cx[b] - bx[b])
            azc = azo[b] - wb2 * (cz[b] - bz[b])
            jx, jz = point_jac(b, cx[b], cz[b])
            for i in range(9):
                bias[i] = bias[i] + hc64.mass[b] * (axc * jx[i] + azc * jz[i])

        qfrc = [-bias[i] for i in range(9)]
        for j in range(3, 9):
            qfrc[j] = qfrc[j] + hc64.gear[j - 3] * u[j - 3] - hc64.stiffness[j] * q_iv[j] - hc64.damping[j] * v_iv[j]

        M_euler = [
            [M[i][j] + (hc64.h * hc64.damping[i] if i == j else 0.0) for j in range(9)]
            for i in range(9)
        ]

        L = [[Interval(0.0)] * 9 for _ in range(9)]
        D = [Interval(0.0)] * 9
        for j in range(9):
            s = Interval(0.0)
            for k in range(j):
                s = s + (L[j][k] * L[j][k]) * D[k]
            dj = M_euler[j][j] - s
            D[j] = dj
            if dj.lo <= 0.0:
                return {"ok": False, "substep": sub, "pivot_idx": j, "pivot_lo": dj.lo, "pivot_hi": dj.hi}
            L[j][j] = Interval(1.0)
            for i in range(j + 1, 9):
                s2 = Interval(0.0)
                for k in range(j):
                    s2 = s2 + L[i][k] * L[j][k] * D[k]
                L[i][j] = (M_euler[i][j] - s2) / dj

        y = [Interval(0.0)] * 9
        for i in range(9):
            s = Interval(0.0)
            for k in range(i):
                s = s + L[i][k] * y[k]
            y[i] = qfrc[i] - s
        z = [y[i] / D[i] for i in range(9)]
        acc = [Interval(0.0)] * 9
        for i in range(8, -1, -1):
            s = Interval(0.0)
            for k in range(i + 1, 9):
                s = s + L[k][i] * acc[k]
            acc[i] = z[i] - s

        v_iv = [v_iv[i] + hc64.h * acc[i] for i in range(9)]
        q_iv = [q_iv[i] + hc64.h * v_iv[i] for i in range(9)]

    max_qw = max(q.width() for q in q_iv[1:])
    max_vw = max(v.width() for v in v_iv)
    return {
        "ok": True,
        "max_qw": max_qw,
        "max_vw": max_vw,
        "v_growth": max_vw / (2.0 * rad),
    }


ELIXIR_EVAL_SCRIPT = r"""
{:ok, src} = Muro.emit_file(System.argv() |> Enum.at(0), RlHalfcheetahHarness)
[{mod, _}] = Code.compile_string(src)
scale = 1_099_511_627_776
to_sint = fn x ->
  k = round(x * scale)
  if k < 0, do: {:sInt, :sneg, -k}, else: {:sInt, :spos, k}
end
sint_to_int = fn
  {:sInt, :spos, m} -> m
  {:sInt, :sneg, m} -> -m
end
sint_to_float = fn s -> sint_to_int.(s) / scale end
to_vec9 = fn xs -> List.to_tuple([:vec9 | Enum.map(xs, to_sint)]) end
to_vec6 = fn xs -> List.to_tuple([:vec6 | Enum.map(xs, to_sint)]) end
to_torque = fn
  -1 -> :tNeg
  0 -> :tZero
  1 -> :tPos
end
to_act = fn xs -> List.to_tuple([:mkAct | Enum.map(xs, to_torque)]) end
v9_ints = fn v -> v |> Tuple.to_list() |> tl() |> Enum.map(sint_to_int) end
v9_flts = fn v -> v |> Tuple.to_list() |> tl() |> Enum.map(sint_to_float) end
max_diff = fn a, b -> Enum.zip(a, b) |> Enum.map(fn {x, y} -> abs(x - y) end) |> Enum.max() end
max_ulp = fn a, b -> Enum.zip(a, b) |> Enum.map(fn {x, y} -> abs(x - y) end) |> Enum.max() end

ref = System.argv() |> Enum.at(1) |> File.read!() |> :json.decode()

eval_suite = fn name, eps, mode ->
  if eps == [] do
    {0, 0, 0, 0}
  else
  t0 = System.monotonic_time(:millisecond)
  acc =
    Enum.reduce(eps, %{s1q: [], s1v: [], s1r: [], h: %{}, uq: 0, uv: 0, ur: 0, u_steps: 0}, fn ep, acc ->
      s0 = {:hcState, to_vec9.(ep["init_qpos"]), to_vec9.(ep["init_qvel"]), 0}
      {_, acc2} =
        ep["steps"]
        |> Enum.with_index(1)
        |> Enum.reduce({s0, acc}, fn {st, idx}, {sr, a} ->
          sx = {:hcState, to_vec9.(st["q_before"]), to_vec9.(st["v_before"]), idx - 1}
          {{:hcState, q1, v1, _}, r1} =
            if mode == :cont, do: mod.stepCont(sx, to_vec6.(st["act"])), else: mod.stepDiscrete(sx, to_act.(st["act_int"]))
          dq1 = max_diff.(v9_flts.(q1), st["q_after"])
          dv1 = max_diff.(v9_flts.(v1), st["v_after"])
          dr1 = abs(sint_to_float.(r1) - st["reward"])
          uq1 = max_ulp.(v9_ints.(q1), st["py_q40_q"])
          uv1 = max_ulp.(v9_ints.(v1), st["py_q40_v"])
          ur1 = abs(sint_to_int.(r1) - st["py_q40_r"])

          {sr2, rr} =
            if mode == :cont, do: mod.stepCont(sr, to_vec6.(st["act"])), else: mod.stepDiscrete(sr, to_act.(st["act_int"]))
          {:hcState, qr, vr, _} = sr2
          uqr = max_ulp.(v9_ints.(qr), st["py_q40_roll_q"])
          uvr = max_ulp.(v9_ints.(vr), st["py_q40_roll_v"])
          urr = abs(sint_to_int.(rr) - st["py_q40_roll_r"])

          h =
            if idx in [5, 10, 20, 50, 100] do
              Map.update(a.h, idx, [{max_diff.(v9_flts.(qr), st["q_after"]), max_diff.(v9_flts.(vr), st["v_after"]), abs(sint_to_float.(rr) - st["reward"])}],
                &[{max_diff.(v9_flts.(qr), st["q_after"]), max_diff.(v9_flts.(vr), st["v_after"]), abs(sint_to_float.(rr) - st["reward"])} | &1])
            else
              a.h
            end
          {sr2, %{a |
            s1q: [dq1 | a.s1q], s1v: [dv1 | a.s1v], s1r: [dr1 | a.s1r], h: h,
            uq: max(a.uq, max(uq1, uqr)),
            uv: max(a.uv, max(uv1, uvr)),
            ur: max(a.ur, max(ur1, urr)),
            u_steps: a.u_steps + 2
          }}
        end)
      acc2
    end)
  dt = System.monotonic_time(:millisecond) - t0
  mean = fn xs -> Enum.sum(xs) / length(xs) end
  fmt = fn x -> :io_lib.format("~.3e", [x]) |> IO.iodata_to_binary() end
  IO.puts("\n=== #{name} (#{length(eps)} rollouts x #{length(hd(eps)["steps"])} steps, #{dt} ms) ===")
  IO.puts("  Python Q40 cross-check (#{acc.u_steps} env steps = #{length(acc.s1q)} 1-step + #{length(acc.s1q)} rollout): max ULP q=#{acc.uq}, v=#{acc.uv}, r=#{acc.ur}")
  IO.puts("  1-step (N=#{length(acc.s1q)}): max|dq|=#{fmt.(Enum.max(acc.s1q))} mean|dq|=#{fmt.(mean.(acc.s1q))} | max|dv|=#{fmt.(Enum.max(acc.s1v))} mean|dv|=#{fmt.(mean.(acc.s1v))} | max|dr|=#{fmt.(Enum.max(acc.s1r))} mean|dr|=#{fmt.(mean.(acc.s1r))}")
  for k <- [5, 10, 20, 50, 100], Map.has_key?(acc.h, k) do
    vs = Map.fetch!(acc.h, k)
    qs = Enum.map(vs, &elem(&1, 0)); vvs = Enum.map(vs, &elem(&1, 1)); rs = Enum.map(vs, &elem(&1, 2))
    IO.puts("  #{String.pad_leading(Integer.to_string(k), 3)}-step: max|dq|=#{fmt.(Enum.max(qs))} mean|dq|=#{fmt.(mean.(qs))} | max|dv|=#{fmt.(Enum.max(vvs))} mean|dv|=#{fmt.(mean.(vvs))} | max|dr|=#{fmt.(Enum.max(rs))} mean|dr|=#{fmt.(mean.(rs))}")
  end
  {acc.uq, acc.uv, acc.ur, acc.u_steps}
  end
end

r1 = eval_suite.("Continuous random [-1,1]^6 (stepCont)", ref["continuous_random"], :cont)
r2 = eval_suite.("Discrete random {-1,0,+1}^6 (stepDiscrete)", ref["discrete_random"], :disc)
r3 = eval_suite.("Periodic upright gait P4-upright (stepDiscrete)", ref["periodic_gait"], :disc)

all_uq = Enum.max([elem(r1, 0), elem(r2, 0), elem(r3, 0)])
all_uv = Enum.max([elem(r1, 1), elem(r2, 1), elem(r3, 1)])
all_ur = Enum.max([elem(r1, 2), elem(r2, 2), elem(r3, 2)])
all_n = elem(r1, 3) + elem(r2, 3) + elem(r3, 3)
IO.puts("\nOverall Muro-emitted Elixir vs Python Q40 (#{all_n} total env steps across all 3 suites): max ULP q=#{all_uq}, v=#{all_uv}, r=#{all_ur}")
if all_uq != 0 or all_uv != 0 or all_ur != 0 do
  raise "Non-zero ULP mismatch between Muro-emitted Elixir and Python Q40"
end
"""


def run_lyapunov_baseline(rollouts=10, steps=100, eps=1e-15):
    """Measure MuJoCo 4.2.0 intrinsic sensitivity to a uniform +eps initial qpos perturbation."""
    env_a = gym.make("HalfCheetah-v5")
    env_b = gym.make("HalfCheetah-v5")
    da = env_a.unwrapped.data
    db = env_b.unwrapped.data
    rng = np.random.default_rng(123)
    horizons = [h for h in (5, 10, 20, 50, 100) if h <= steps]
    per_h = {h: [] for h in horizons}
    t0 = time.time()
    for ep in range(rollouts):
        env_a.reset(seed=ep)
        env_b.reset(seed=ep)
        q0 = da.qpos.copy() + eps
        v0 = da.qvel.copy()
        env_b.unwrapped.set_state(q0, v0)
        for t in range(1, steps + 1):
            act = rng.uniform(-1.0, 1.0, size=6)
            env_a.step(act)
            env_b.step(act)
            if t in per_h:
                per_h[t].append(float(np.max(np.abs(da.qpos - db.qpos))))
    dt = time.time() - t0
    print(f"MuJoCo {mujoco.__version__} +{eps:.0e} initial qpos perturbation ({rollouts} rollouts x {steps} steps, {dt:.2f}s):", flush=True)
    for h in horizons:
        vals = per_h[h]
        print(f"  {h:3d}-step: max|dq|={max(vals):.3e} mean|dq|={np.mean(vals):.3e}", flush=True)
    env_a.close()
    env_b.close()


def run_precision_sweep(f64_rollouts=10, f64_steps=100, q_rollouts=5, q_steps=50):
    env = gym.make("HalfCheetah-v5")
    u = env.unwrapped
    m, d = u.model, u.data
    hc64 = HalfCheetahFloat64(m)

    # Float64 baseline (10 rollouts x 100 steps)
    t0 = time.time()
    rng = np.random.default_rng(123)
    e1q, e1v, e1r, e20q = [], [], [], []
    for ep in range(f64_rollouts):
        env.reset(seed=ep)
        qm, vm = d.qpos.copy(), d.qvel.copy()
        for t in range(f64_steps):
            act = rng.uniform(-1.0, 1.0, size=6)
            qs, vs, rs = hc64.step(d.qpos.copy(), d.qvel.copy(), act)
            _, r_ref, _, _, _ = env.step(act)
            e1q.append(float(np.max(np.abs(qs - d.qpos))))
            e1v.append(float(np.max(np.abs(vs - d.qvel))))
            e1r.append(abs(rs - r_ref))
            qm, vm, _ = hc64.step(qm, vm, act)
            if t == 19:
                e20q.append(float(np.max(np.abs(qm - d.qpos))))
    print(
        f"f64  ({f64_rollouts}x{f64_steps}, {time.time()-t0:.1f}s) | "
        f"1-step max|dq|={max(e1q):.3e} mean={np.mean(e1q):.3e} max|dv|={max(e1v):.3e} max|dr|={max(e1r):.3e} | "
        f"20-step max|dq|={max(e20q):.3e} mean={np.mean(e20q):.3e}",
        flush=True,
    )

    for qbits in [16, 20, 24, 28, 32, 40]:
        t0 = time.time()
        fx = HalfCheetahFixed(m, qbits)
        S = fx.S
        rng = np.random.default_rng(123)
        e1q, e1v, e1r, e10q, e20q, e50q = [], [], [], [], [], []
        for ep in range(q_rollouts):
            env.reset(seed=ep)
            qm = [int(round(x * S)) for x in d.qpos]
            vm = [int(round(x * S)) for x in d.qvel]
            for t in range(q_steps):
                act = rng.uniform(-1.0, 1.0, size=6)
                aq = [int(round(x * S)) for x in act]
                qs, vs, rs = fx.step([int(round(x * S)) for x in d.qpos], [int(round(x * S)) for x in d.qvel], aq)
                _, r_ref, _, _, _ = env.step(act)
                e1q.append(max(abs(qs[i] / S - d.qpos[i]) for i in range(9)))
                e1v.append(max(abs(vs[i] / S - d.qvel[i]) for i in range(9)))
                e1r.append(abs(rs / S - r_ref))
                qm, vm, _ = fx.step(qm, vm, aq)
                dq = max(abs(qm[i] / S - d.qpos[i]) for i in range(9))
                if t == 9: e10q.append(dq)
                if t == 19: e20q.append(dq)
                if t == q_steps - 1: e50q.append(dq)
        print(
            f"Q{qbits:2d}  ({q_rollouts}x{q_steps}, {time.time()-t0:.1f}s) | "
            f"1-step max|dq|={max(e1q):.3e} mean={np.mean(e1q):.3e} max|dv|={max(e1v):.3e} max|dr|={max(e1r):.3e} | "
            f"10-step={max(e10q):.3e} | 20-step={max(e20q):.3e} | {q_steps}-step={max(e50q):.3e}",
            flush=True,
        )
    env.close()


def run_phase2_diagnostics():
    """Run Phase 2 box-CEGAR feasibility diagnostics on the unsimplified 17D dynamics."""
    env = gym.make("HalfCheetah-v5")
    env_fd = gym.make("HalfCheetah-v5")
    env.reset(seed=0)
    env_fd.reset(seed=0)
    m, d = env.unwrapped.model, env.unwrapped.data
    d_fd = env_fd.unwrapped.data
    hc64 = HalfCheetahFloat64(m)

    # 1. Free-space interval arithmetic through 9x9 LDL^T (zero contacts, zero limits, zero QP)
    print("1. Free-space interval arithmetic through 9x9 LDL^T (zero contacts, zero limits, zero Newton QP):", flush=True)
    alt_ctrl = np.array([1.0, -1.0, 1.0, -1.0, 1.0, -1.0], dtype=np.float64)
    for rad in (0.1, 0.01, 1e-6):
        res = free_space_interval_step(hc64, np.zeros(9), np.zeros(9), alt_ctrl, rad)
        if not res["ok"]:
            print(
                f"  origin rad={rad:g}: substep {res['substep']} pivot crosses zero: "
                f"D[{res['pivot_idx']}] in [{res['pivot_lo']:.3f}, {res['pivot_hi']:.3f}]",
                flush=True,
            )
        else:
            print(
                f"  origin rad={rad:g}: 5 substeps max_qw={res['max_qw']:.3e}, "
                f"max_vw={res['max_vw']:.4f} ({res['v_growth']:.2e}x velocity width growth from {2.0*rad:.0e})",
                flush=True,
            )

    # Zero-start P4-upright trajectory to steady state (t=400) for gait interval test
    env.unwrapped.set_state(np.zeros(9), np.zeros(9))
    for t in range(400):
        env.step(np.array(p4_upright_action_int(t), dtype=np.float64))
    q_gait, v_gait = d.qpos.copy(), d.qvel.copy()
    gait_res = free_space_interval_step(
        hc64, q_gait, v_gait, np.array(p4_upright_action_int(400), dtype=np.float64), 1e-6
    )
    if not gait_res["ok"]:
        print(
            f"  P4-upright steady state (t=400) rad=1e-6: substep {gait_res['substep']} pivot crosses zero: "
            f"D[{gait_res['pivot_idx']}] in [{gait_res['pivot_lo']:.3f}, {gait_res['pivot_hi']:.3f}]",
            flush=True,
        )
    else:
        print(
            f"  P4-upright steady state (t=400) rad=1e-6: 5 substeps max_vw={gait_res['max_vw']:.4f} "
            f"({gait_res['v_growth']:.2e}x)",
            flush=True,
        )

    # 2. P4-upright real MuJoCo rollout summary (20 Gymnasium seeds x 1000 steps)
    rets, vxs, max_pitches = [], [], []
    for seed in range(20):
        env.reset(seed=seed)
        x0 = float(d.qpos[0])
        tot_r = 0.0
        mp = 0.0
        for t in range(1000):
            _, r, _, _, _ = env.step(np.array(p4_upright_action_int(t), dtype=np.float64))
            tot_r += r
            mp = max(mp, abs(float(d.qpos[2])))
        rets.append(tot_r)
        vxs.append((float(d.qpos[0]) - x0) / 50.0)
        max_pitches.append(mp)
    upright_ct = sum(1 for p in max_pitches if p < 1.0)
    print(
        f"2. P4-upright real MuJoCo rollout (20 seeds x 1000 steps): "
        f"mean return={np.mean(rets):.1f} (min {min(rets):.1f}), "
        f"mean vx={np.mean(vxs):.2f} m/s (min {min(vxs):.2f}), "
        f"max |pitch|={max(max_pitches):.3f} rad ({upright_ct}/20 upright)",
        flush=True,
    )

    # 3. Single-step 17x17 Jacobian norms, period-4 monodromy Jacobian, and nonlinear remainder
    def step_17(s17, act):
        env_fd.unwrapped.set_state(np.concatenate([[0.0], s17[:8]]), s17[8:])
        env_fd.step(act)
        return np.concatenate([d_fd.qpos[1:], d_fd.qvel])

    def jac_17(s17, act, eps=1e-6):
        J = np.zeros((17, 17))
        for k in range(17):
            sp = s17.copy(); sp[k] += eps
            sm = s17.copy(); sm[k] -= eps
            J[:, k] = (step_17(sp, act) - step_17(sm, act)) / (2.0 * eps)
        return J

    # Period-4 Jacobian at t=300 (zero-start)
    env.unwrapped.set_state(np.zeros(9), np.zeros(9))
    for t in range(300):
        env.step(np.array(p4_upright_action_int(t), dtype=np.float64))
    J_p300 = np.eye(17)
    for k in range(4):
        s = np.concatenate([d.qpos[1:], d.qvel])
        act = np.array(p4_upright_action_int(300 + k), dtype=np.float64)
        J_p300 = jac_17(s, act) @ J_p300
        env.step(act)
    rho_300 = float(np.max(np.abs(np.linalg.eigvals(J_p300))))
    jp_inf_300 = float(np.linalg.norm(J_p300, np.inf))

    # Continue to t=400 and evaluate 20 steady single-step Jacobians + period-4 + nonlinear remainder
    for t in range(304, 400):
        env.step(np.array(p4_upright_action_int(t), dtype=np.float64))
    s_400 = np.concatenate([d.qpos[1:], d.qvel])
    a_400 = np.array(p4_upright_action_int(400), dtype=np.float64)
    infs, twos = [], []
    J_p400 = np.eye(17)
    J_at_400 = None
    for k in range(20):
        s = np.concatenate([d.qpos[1:], d.qvel])
        act = np.array(p4_upright_action_int(400 + k), dtype=np.float64)
        J = jac_17(s, act)
        if k == 0:
            J_at_400 = J
        infs.append(float(np.linalg.norm(J, np.inf)))
        twos.append(float(np.linalg.norm(J, 2)))
        if k < 4:
            J_p400 = J @ J_p400
        env.step(act)
    rho_400 = float(np.max(np.abs(np.linalg.eigvals(J_p400))))
    jp_inf_400 = float(np.linalg.norm(J_p400, np.inf))

    # Nonlinear contact-switching remainder at t=400, rad=0.1 (200 uniform samples)
    y0 = step_17(s_400, a_400)
    rng_rem = np.random.default_rng(0)
    max_rem = 0.0
    for _ in range(200):
        ds = rng_rem.uniform(-0.1, 0.1, size=17)
        y = step_17(s_400 + ds, a_400)
        rem = float(np.max(np.abs((y - y0) - J_at_400 @ ds)))
        if rem > max_rem:
            max_rem = rem

    print(
        f"3. Exact 17x17 Jacobian norms on P4-upright (zero-start, 20 steady steps t=400..419):\n"
        f"  ||J_1||_inf: min={min(infs):.2f}, mean={np.mean(infs):.2f}, max={max(infs):.2f}\n"
        f"  ||J_1||_2  : min={min(twos):.2f}, mean={np.mean(twos):.2f}, max={max(twos):.2f}\n"
        f"  4-step J_P at t=300: rho={rho_300:.2f}, ||J_P||_inf={jp_inf_300:.2f}\n"
        f"  4-step J_P at t=400: rho={rho_400:.2f}, ||J_P||_inf={jp_inf_400:.2f}\n"
        f"  Nonlinear contact-switching remainder at t=400 (rad=0.1, 200 samples): "
        f"max={max_rem:.2f} ({max_rem / 0.1:.0f}x initial radius)",
        flush=True,
    )
    env.close()
    env_fd.close()


def round_half_away(x):
    """Exact IEEE-754 round-half-away-from-zero matching Elixir/Erlang round/1."""
    if x >= 0.0:
        f = math.floor(x)
        return int(f + 1) if (x - f) >= 0.5 else int(f)
    c = math.ceil(x)
    return int(c - 1) if (c - x) >= 0.5 else int(c)


def run_muro_elixir_fidelity(repo_root, cont_rollouts=20, disc_rollouts=10, gait_rollouts=5, steps=100):
    env = gym.make("HalfCheetah-v5")
    u = env.unwrapped
    m, d = u.model, u.data
    fx40 = HalfCheetahFixed(m, 40)
    S = 1 << 40
    to_q40 = lambda xs: [round_half_away(float(x) * S) for x in xs]

    ref = {"continuous_random": [], "discrete_random": [], "periodic_gait": []}
    rng = np.random.default_rng(2026)

    t0 = time.time()
    for ep in range(cont_rollouts):
        env.reset(seed=ep)
        init_q = d.qpos.tolist()
        init_v = d.qvel.tolist()
        rq, rv = to_q40(init_q), to_q40(init_v)
        rec = {"seed": ep, "init_qpos": init_q, "init_qvel": init_v, "steps": []}
        for t in range(steps):
            qb, vb = d.qpos.tolist(), d.qvel.tolist()
            act = rng.uniform(-1.0, 1.0, size=6)
            act_l = act.tolist()
            act_q = to_q40(act_l)
            _, r, _, _, _ = env.step(act)
            qq, vv, rr = fx40.step(to_q40(qb), to_q40(vb), act_q)
            rq, rv, r_roll = fx40.step(rq, rv, act_q)
            rec["steps"].append({
                "q_before": qb, "v_before": vb, "act": act_l,
                "q_after": d.qpos.tolist(), "v_after": d.qvel.tolist(), "reward": float(r),
                "py_q40_q": qq, "py_q40_v": vv, "py_q40_r": rr,
                "py_q40_roll_q": rq, "py_q40_roll_v": rv, "py_q40_roll_r": r_roll,
            })
        ref["continuous_random"].append(rec)

    for ep in range(disc_rollouts):
        env.reset(seed=100 + ep)
        init_q = d.qpos.tolist()
        init_v = d.qvel.tolist()
        rq, rv = to_q40(init_q), to_q40(init_v)
        rec = {"seed": 100 + ep, "init_qpos": init_q, "init_qvel": init_v, "steps": []}
        for t in range(steps):
            qb, vb = d.qpos.tolist(), d.qvel.tolist()
            act_i = rng.integers(-1, 2, size=6)
            act_il = act_i.tolist()
            act_q = [a * S for a in act_il]
            _, r, _, _, _ = env.step(act_i.astype(np.float64))
            qq, vv, rr = fx40.step(to_q40(qb), to_q40(vb), act_q)
            rq, rv, r_roll = fx40.step(rq, rv, act_q)
            rec["steps"].append({
                "q_before": qb, "v_before": vb, "act_int": act_il,
                "q_after": d.qpos.tolist(), "v_after": d.qvel.tolist(), "reward": float(r),
                "py_q40_q": qq, "py_q40_v": vv, "py_q40_r": rr,
                "py_q40_roll_q": rq, "py_q40_roll_v": rv, "py_q40_roll_r": r_roll,
            })
        ref["discrete_random"].append(rec)

    for ep in range(gait_rollouts):
        env.reset(seed=200 + ep)
        init_q = d.qpos.tolist()
        init_v = d.qvel.tolist()
        rq, rv = to_q40(init_q), to_q40(init_v)
        rec = {"seed": 200 + ep, "init_qpos": init_q, "init_qvel": init_v, "steps": []}
        for t in range(steps):
            qb, vb = d.qpos.tolist(), d.qvel.tolist()
            act_i = p4_upright_action_int(t)
            act_q = [a * S for a in act_i]
            _, r, _, _, _ = env.step(np.array(act_i, dtype=np.float64))
            qq, vv, rr = fx40.step(to_q40(qb), to_q40(vb), act_q)
            rq, rv, r_roll = fx40.step(rq, rv, act_q)
            rec["steps"].append({
                "q_before": qb, "v_before": vb, "act_int": act_i,
                "q_after": d.qpos.tolist(), "v_after": d.qvel.tolist(), "reward": float(r),
                "py_q40_q": qq, "py_q40_v": vv, "py_q40_r": rr,
                "py_q40_roll_q": rq, "py_q40_roll_v": rv, "py_q40_roll_r": r_roll,
            })
        ref["periodic_gait"].append(rec)
    env.close()

    total_steps = (cont_rollouts + disc_rollouts + gait_rollouts) * steps
    print(
        f"Prepared MuJoCo + Python Q40 reference ({total_steps} 1-step + {total_steps} rollout steps) in {time.time()-t0:.1f}s",
        flush=True,
    )

    with tempfile.TemporaryDirectory() as td:
        ref_path = os.path.join(td, "ref.json")
        exs_path = os.path.join(td, "eval.exs")
        with open(ref_path, "w") as f:
            json.dump(ref, f)
        with open(exs_path, "w") as f:
            f.write(ELIXIR_EVAL_SCRIPT)
        book_path = os.path.join(repo_root, "examples", "rl_halfcheetah.muro")
        subprocess.run(["mix", "run", exs_path, book_path, ref_path], cwd=repo_root, check=True)


def main():
    parser = argparse.ArgumentParser(description="HalfCheetah-v5 MuJoCo vs Muro fidelity harness")
    parser.add_argument(
        "--lyapunov",
        action="store_true",
        help="Run MuJoCo 1e-15 initial-state Lyapunov baseline (enabled by default; combine with --skip-elixir to run standalone)",
    )
    parser.add_argument("--sweep", action="store_true", help="Run float64 (10x100) and Q16..Q40 (5x50) precision sweep")
    parser.add_argument(
        "--phase2-diagnostics",
        action="store_true",
        help="Run Phase 2 free-space interval-arithmetic, P4-upright, and 17x17 Jacobian diagnostics",
    )
    parser.add_argument("--rollouts", type=int, default=20, help="Continuous random rollouts for Elixir comparison")
    parser.add_argument("--disc-rollouts", type=int, default=10, help="Discrete random rollouts for Elixir comparison")
    parser.add_argument("--gait-rollouts", type=int, default=5, help="Periodic upright gait rollouts for Elixir comparison")
    parser.add_argument("--steps", type=int, default=100, help="Steps per rollout for Elixir comparison")
    parser.add_argument(
        "--skip-elixir",
        action="store_true",
        help="Skip Muro-emitted Elixir evaluation (useful for fast standalone --lyapunov, --sweep, or --phase2-diagnostics runs)",
    )
    args = parser.parse_args()

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    print(f"Reference versions: MuJoCo {mujoco.__version__}, Gymnasium {gym.__version__}", flush=True)

    with tempfile.TemporaryDirectory() as workdir:
        os.chdir(workdir)
        print("\n=== MuJoCo 4.2.0 Lyapunov sensitivity baseline (10 rollouts x 100 steps) ===", flush=True)
        run_lyapunov_baseline(rollouts=10, steps=100, eps=1e-15)
        if args.sweep:
            print("\n=== Precision sweep (float64 10x100, Q16..Q40 5x50) ===", flush=True)
            run_precision_sweep(f64_rollouts=10, f64_steps=100, q_rollouts=5, q_steps=50)
        if args.phase2_diagnostics:
            print("\n=== Phase 2 formal-verification diagnostics ===", flush=True)
            run_phase2_diagnostics()
        if not args.skip_elixir:
            print("\n=== Emitted Muro Elixir vs real MuJoCo HalfCheetah-v5 ===", flush=True)
            run_muro_elixir_fidelity(
                repo_root,
                cont_rollouts=args.rollouts,
                disc_rollouts=args.disc_rollouts,
                gait_rollouts=args.gait_rollouts,
                steps=args.steps,
            )


if __name__ == "__main__":
    main()
