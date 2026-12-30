#!/usr/bin/env python3
"""MuJoCo 4.2.0 / Gymnasium 1.4.0 HalfCheetah-v5 fidelity harness for examples/rl_halfcheetah.muro.

Compares real MuJoCo HalfCheetah-v5 rollouts against:
  1. The exact MuJoCo-faithful planar algorithm in float64 (verifying algebraic equivalence).
  2. MuJoCo's own 1e-15 initial-state perturbation (Lyapunov sensitivity baseline).
  3. A fixed-point precision sweep (Q16, Q20, Q24, Q28, Q32, Q40).
  4. The actual Muro-emitted Elixir module compiled from examples/rl_halfcheetah.muro
     across continuous random [-1, 1]^6, discrete random {-1, 0, +1}^6, and upright
     periodic running gait sequences.
  5. Optional Phase 2 formal-verification diagnostics (--phase2-diagnostics): direct
     free-space interval arithmetic expansion and single-step Jacobian norms.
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

    def ldlt_solve9(self, A, b):
        L = [[0] * 9 for _ in range(9)]
        D = [0] * 9
        for j in range(9):
            s = sum(self.mul(self.mul(L[j][k], L[j][k]), D[k]) for k in range(j))
            dj = A[j][j] - s
            D[j] = dj
            L[j][j] = self.S
            for i in range(j + 1, 9):
                s2 = sum(self.mul(self.mul(L[i][k], L[j][k]), D[k]) for k in range(j))
                L[i][j] = self.div(A[i][j] - s2, dj)
        y = [0] * 9
        for i in range(9):
            y[i] = b[i] - sum(self.mul(L[i][k], y[k]) for k in range(i))
        z = [self.div(y[i], D[i]) for i in range(9)]
        x = [0] * 9
        for i in range(8, -1, -1):
            x[i] = z[i] - sum(self.mul(L[k][i], x[k]) for k in range(i + 1, 9))
        return x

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

    def _point_jac(self, b, px, pz, bx, bz):
        jx = [0] * 9; jz = [0] * 9
        jx[0] = self.S; jz[1] = self.S
        for k in [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6]][b]:
            j = 2 if k == 0 else k + 2
            jx[j] = pz - bz[k]
            jz[j] = bx[k] - px
        return jx, jz

    def _body_jth(self, b):
        jth = [0] * 9
        for k in [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6]][b]:
            jth[2 if k == 0 else k + 2] = self.S
        return jth

    def vdot(self, a, b):
        return sum(self.mul(a[i], b[i]) for i in range(9))

    def mvec(self, M, v):
        return [self.vdot(M[i], v) for i in range(9)]

    def substep(self, qpos, qvel, ctrl):
        bx = [0] * 7; bz = [0] * 7; th = [0] * 7; cth = [0] * 7; sth = [0] * 7; cx = [0] * 7; cz = [0] * 7
        parents = [-1, 0, 1, 2, 0, 4, 5]
        q_idx = [2, 3, 4, 5, 6, 7, 8]
        for b in range(7):
            lx, lz = self.body_pos[b]; ix, iz = self.body_ipos[b]
            if b == 0:
                bx[0] = qpos[0] + lx; bz[0] = qpos[1] + lz; th[0] = qpos[2]
            else:
                p = parents[b]
                bx[b] = bx[p] + self.mul(cth[p], lx) + self.mul(sth[p], lz)
                bz[b] = bz[p] + self.mul(cth[p], lz) - self.mul(sth[p], lx)
                th[b] = th[p] + qpos[q_idx[b]]
            sth[b], cth[b] = self.sincos(th[b])
            cx[b] = bx[b] + self.mul(cth[b], ix) + self.mul(sth[b], iz)
            cz[b] = bz[b] + self.mul(cth[b], iz) - self.mul(sth[b], ix)

        M = [[self.armature[i] if i == j else 0 for j in range(9)] for i in range(9)]
        for b in range(7):
            jx, jz = self._point_jac(b, cx[b], cz[b], bx, bz)
            jth = self._body_jth(b)
            mb, ib = self.mass[b], self.Iyy[b]
            for i in range(9):
                wx, wz, wt = self.mul(mb, jx[i]), self.mul(mb, jz[i]), self.mul(ib, jth[i])
                for j in range(9):
                    M[i][j] += self.mul(wx, jx[j]) + self.mul(wz, jz[j]) + self.mul(wt, jth[j])

        w = [0] * 7; axo = [0] * 7; azo = [0] * 7; bias = [0] * 9
        for b in range(7):
            if b == 0:
                w[0] = qvel[2]; axo[0] = 0; azo[0] = self.GRAV_UP
            else:
                p = parents[b]
                w[b] = w[p] + qvel[q_idx[b]]
                wp2 = self.mul(w[p], w[p])
                axo[b] = axo[p] - self.mul(wp2, bx[b] - bx[p])
                azo[b] = azo[p] - self.mul(wp2, bz[b] - bz[p])
            wb2 = self.mul(w[b], w[b])
            axc = axo[b] - self.mul(wb2, cx[b] - bx[b])
            azc = azo[b] - self.mul(wb2, cz[b] - bz[b])
            jx, jz = self._point_jac(b, cx[b], cz[b], bx, bz)
            mx, mz = self.mul(self.mass[b], axc), self.mul(self.mass[b], azc)
            for i in range(9):
                bias[i] += self.mul(mx, jx[i]) + self.mul(mz, jz[i])

        qfrc_smooth = [-bias[i] for i in range(9)]
        for j in range(3, 9):
            u = max(-self.S, min(self.S, ctrl[j - 3]))
            qfrc_smooth[j] = self.mul(u, self.gear[j - 3]) - self.mul(qpos[j], self.stiffness[j]) - self.mul(qvel[j], self.damping[j]) - bias[j]

        qacc_smooth = self.ldlt_solve9(M, qfrc_smooth)
        rows = []
        for j in range(3, 9):
            lo, hi = self.jnt_range[j]
            dlo = qpos[j] - lo; dhi = hi - qpos[j]
            if dlo < 0:
                imp = self._imp(-dlo, self.W_LIM)
                rN = ((((self.S - imp) << self.Q) // imp) * self.dof_invw0[j]) >> self.Q
                D = 0 if rN == 0 else ((self.S * self.S) // rN)
                J = [0] * 9; J[j] = self.S
                rows.append((J, D, -self.mul(qvel[j], self.B) - self.mul(self.mul(dlo, imp), self.K)))
            elif dhi < 0:
                imp = self._imp(-dhi, self.W_LIM)
                rN = ((((self.S - imp) << self.Q) // imp) * self.dof_invw0[j]) >> self.Q
                D = 0 if rN == 0 else ((self.S * self.S) // rN)
                J = [0] * 9; J[j] = -self.S
                rows.append((J, D, self.mul(qvel[j], self.B) - self.mul(self.mul(dhi, imp), self.K)))

        for b, (x1, z1), (x2, z2) in self.capsules:
            for lx, lz in [(x1, z1), (x2, z2)]:
                px = bx[b] + self.mul(cth[b], lx) + self.mul(sth[b], lz)
                pz = bz[b] + self.mul(cth[b], lz) - self.mul(sth[b], lx)
                dist = pz - self.CAP_R
                if dist < 0:
                    imp = self._imp(-dist, self.W_CON)
                    rN = ((((self.S - imp) << self.Q) // imp) * self.diagA[b]) >> self.Q
                    D = 0 if rN == 0 else ((self.S * self.S) // rN)
                    kimpd = self.mul(self.mul(dist, imp), self.K)
                    jx, jn = self._point_jac(b, px, self.half(dist), bx, bz)
                    muJx = [self.mul(self.MU, x) for x in jx]
                    j0 = [jn[i] - muJx[i] for i in range(9)]
                    j1 = [jn[i] + muJx[i] for i in range(9)]
                    rows.append((j0, D, -self.mul(self.vdot(j0, qvel), self.B) - kimpd))
                    rows.append((j1, D, -self.mul(self.vdot(j1, qvel), self.B) - kimpd))
                    rows.append((jn, 2 * D, -self.mul(self.vdot(jn, qvel), self.B) - kimpd))

        qfrc_con = [0] * 9
        if rows:
            qacc = list(qacc_smooth)
            for _ in range(10):
                g = self.mvec(M, [qacc[i] - qacc_smooth[i] for i in range(9)])
                H = [list(r) for r in M]
                for J, D, aref in rows:
                    r = self.vdot(J, qacc) - aref
                    if r < 0:
                        dr = self.mul(D, r)
                        for i in range(9):
                            g[i] += self.mul(dr, J[i])
                            wJ = self.mul(D, J[i])
                            for j in range(9):
                                H[i][j] += self.mul(wJ, J[j])
                if max(abs(x) for x in g) <= 2:
                    break
                da = self.ldlt_solve9(H, [-x for x in g])
                dMd = self.vdot(da, self.mvec(M, da))
                dMa = self.vdot(da, self.mvec(M, [qacc[i] - qacc_smooth[i] for i in range(9)]))
                res = [(D, self.vdot(J, qacc) - aref, self.vdot(J, da)) for J, D, aref in rows]

                def phi(a):
                    p1 = dMa + self.mul(a, dMd); p2 = dMd
                    for D_i, r0, jda in res:
                        ra = r0 + self.mul(a, jda)
                        if ra < 0:
                            dj = self.mul(D_i, jda)
                            p1 += self.mul(dj, ra); p2 += self.mul(dj, jda)
                    return p1, p2

                p1_1, _ = phi(self.S)
                if p1_1 <= 0:
                    alpha = self.S
                else:
                    lo, hi, alpha = 0, self.S, self.HALF
                    for _ in range(10):
                        p1, p2 = phi(alpha)
                        if p1 == 0 or abs(hi - lo) <= 1:
                            break
                        if p1 < 0: lo = alpha
                        else: hi = alpha
                        mid = self.half(lo + hi)
                        cand = (alpha - self.div(p1, p2)) if p2 > 0 else mid
                        alpha = cand if (lo < cand < hi) else mid
                qacc = [qacc[i] + self.mul(alpha, da[i]) for i in range(9)]
            for J, D, aref in rows:
                r = self.vdot(J, qacc) - aref
                if r < 0:
                    f = -self.mul(D, r)
                    for i in range(9):
                        qfrc_con[i] += self.mul(f, J[i])

        M_euler = [list(r) for r in M]
        for i in range(9):
            M_euler[i][i] += self.hdamp[i]
        qacc_euler = self.ldlt_solve9(M_euler, [qfrc_smooth[i] + qfrc_con[i] for i in range(9)])
        qvel_new = [qvel[i] + self.mul(self.H, qacc_euler[i]) for i in range(9)]
        qpos_new = [qpos[i] + self.mul(self.H, qvel_new[i]) for i in range(9)]
        return qpos_new, qvel_new

    def step(self, qpos, qvel, ctrl):
        x0 = qpos[0]
        q, v = list(qpos), list(qvel)
        for _ in range(self.frame_skip):
            q, v = self.substep(q, v, ctrl)
        fwd = self.mul(q[0] - x0, self.INV_DT)
        cc = self.mul(sum(self.mul(a, a) for a in ctrl), self.CTRL_W)
        return q, v, fwd - cc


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

ref = System.argv() |> Enum.at(1) |> File.read!() |> :json.decode()

# Cross-check Muro-emitted Elixir vs Python Q40 on first 10 steps
ep0 = hd(ref["continuous_random"])
ulps =
  ep0["steps"]
  |> Enum.take(10)
  |> Enum.with_index()
  |> Enum.map(fn {st, i} ->
    s0 = {:hcState, to_vec9.(st["q_before"]), to_vec9.(st["v_before"]), i}
    {{:hcState, q1, v1, _}, r1} = mod.stepCont(s0, to_vec6.(st["act"]))
    dq = Enum.zip(v9_ints.(q1), st["py_q40_q"]) |> Enum.map(fn {a, b} -> abs(a - b) end) |> Enum.max()
    dv = Enum.zip(v9_ints.(v1), st["py_q40_v"]) |> Enum.map(fn {a, b} -> abs(a - b) end) |> Enum.max()
    dr = abs(sint_to_int.(r1) - st["py_q40_r"])
    {dq, dv, dr}
  end)
IO.puts("Muro-emitted Elixir vs Python Q40 (10 steps): max ULP q=#{ulps |> Enum.map(&elem(&1,0)) |> Enum.max()}, v=#{ulps |> Enum.map(&elem(&1,1)) |> Enum.max()}, r=#{ulps |> Enum.map(&elem(&1,2)) |> Enum.max()}")

eval_suite = fn name, eps, mode ->
  t0 = System.monotonic_time(:millisecond)
  acc =
    Enum.reduce(eps, %{s1q: [], s1v: [], s1r: [], h: %{}}, fn ep, acc ->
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
          {sr2, rr} =
            if mode == :cont, do: mod.stepCont(sr, to_vec6.(st["act"])), else: mod.stepDiscrete(sr, to_act.(st["act_int"]))
          {:hcState, qr, vr, _} = sr2
          h =
            if idx in [5, 10, 20, 50, 100] do
              Map.update(a.h, idx, [{max_diff.(v9_flts.(qr), st["q_after"]), max_diff.(v9_flts.(vr), st["v_after"]), abs(sint_to_float.(rr) - st["reward"])}],
                &[{max_diff.(v9_flts.(qr), st["q_after"]), max_diff.(v9_flts.(vr), st["v_after"]), abs(sint_to_float.(rr) - st["reward"])} | &1])
            else
              a.h
            end
          {sr2, %{a | s1q: [dq1 | a.s1q], s1v: [dv1 | a.s1v], s1r: [dr1 | a.s1r], h: h}}
        end)
      acc2
    end)
  dt = System.monotonic_time(:millisecond) - t0
  mean = fn xs -> Enum.sum(xs) / length(xs) end
  fmt = fn x -> :io_lib.format("~.3e", [x]) |> IO.iodata_to_binary() end
  IO.puts("\n=== #{name} (#{length(eps)} rollouts x #{length(hd(eps)["steps"])} steps, #{dt} ms) ===")
  IO.puts("  1-step (N=#{length(acc.s1q)}): max|dq|=#{fmt.(Enum.max(acc.s1q))} mean|dq|=#{fmt.(mean.(acc.s1q))} | max|dv|=#{fmt.(Enum.max(acc.s1v))} mean|dv|=#{fmt.(mean.(acc.s1v))} | max|dr|=#{fmt.(Enum.max(acc.s1r))} mean|dr|=#{fmt.(mean.(acc.s1r))}")
  for k <- [5, 10, 20, 50, 100], Map.has_key?(acc.h, k) do
    vs = Map.fetch!(acc.h, k)
    qs = Enum.map(vs, &elem(&1, 0)); vvs = Enum.map(vs, &elem(&1, 1)); rs = Enum.map(vs, &elem(&1, 2))
    IO.puts("  #{String.pad_leading(Integer.to_string(k), 3)}-step: max|dq|=#{fmt.(Enum.max(qs))} mean|dq|=#{fmt.(mean.(qs))} | max|dv|=#{fmt.(Enum.max(vvs))} mean|dv|=#{fmt.(mean.(vvs))} | max|dr|=#{fmt.(Enum.max(rs))} mean|dr|=#{fmt.(mean.(rs))}")
  end
end

eval_suite.("Continuous random [-1,1]^6 (stepCont)", ref["continuous_random"], :cont)
eval_suite.("Discrete random {-1,0,+1}^6 (stepDiscrete)", ref["discrete_random"], :disc)
eval_suite.("Periodic upright gait P4-upright (stepDiscrete)", ref["periodic_gait"], :disc)
"""


def run_precision_sweep(rollouts=5, steps=50):
    env = gym.make("HalfCheetah-v5")
    u = env.unwrapped
    m, d = u.model, u.data
    hc64 = HalfCheetahFloat64(m)

    # Float64 baseline
    rng = np.random.default_rng(123)
    e1q, e1v, e1r, e20q = [], [], [], []
    for ep in range(rollouts):
        env.reset(seed=ep)
        qm, vm = d.qpos.copy(), d.qvel.copy()
        for t in range(steps):
            act = rng.uniform(-1.0, 1.0, size=6)
            qs, vs, rs = hc64.step(d.qpos.copy(), d.qvel.copy(), act)
            _, r_ref, _, _, _ = env.step(act)
            e1q.append(float(np.max(np.abs(qs - d.qpos))))
            e1v.append(float(np.max(np.abs(vs - d.qvel))))
            e1r.append(abs(rs - r_ref))
            qm, vm, _ = hc64.step(qm, vm, act)
            if t == 19:
                e20q.append(float(np.max(np.abs(qm - d.qpos))))
    print(f"f64  | 1-step max|dq|={max(e1q):.3e} mean={np.mean(e1q):.3e} max|dv|={max(e1v):.3e} max|dr|={max(e1r):.3e} | 20-step max|dq|={max(e20q):.3e}")

    for qbits in [16, 20, 24, 28, 32, 40]:
        t0 = time.time()
        fx = HalfCheetahFixed(m, qbits)
        S = fx.S
        rng = np.random.default_rng(123)
        e1q, e1v, e1r, e10q, e20q, e50q = [], [], [], [], [], []
        for ep in range(rollouts):
            env.reset(seed=ep)
            qm = [int(round(x * S)) for x in d.qpos]
            vm = [int(round(x * S)) for x in d.qvel]
            for t in range(steps):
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
                if t == steps - 1: e50q.append(dq)
        print(f"Q{qbits:2d}  ({time.time()-t0:.1f}s) | 1-step max|dq|={max(e1q):.3e} mean={np.mean(e1q):.3e} max|dv|={max(e1v):.3e} max|dr|={max(e1r):.3e} | "
              f"10-step={max(e10q):.3e} | 20-step={max(e20q):.3e} | {steps}-step={max(e50q):.3e}")
    env.close()


def run_muro_elixir_fidelity(repo_root, cont_rollouts=20, disc_rollouts=10, gait_rollouts=5, steps=100):
    env = gym.make("HalfCheetah-v5")
    u = env.unwrapped
    m, d = u.model, u.data
    fx40 = HalfCheetahFixed(m, 40)
    S = 1 << 40
    to_q40 = lambda xs: [int(round(float(x) * S)) for x in xs]

    ref = {"continuous_random": [], "discrete_random": [], "periodic_gait": []}
    rng = np.random.default_rng(2026)

    for ep in range(cont_rollouts):
        env.reset(seed=ep)
        rec = {"seed": ep, "init_qpos": d.qpos.tolist(), "init_qvel": d.qvel.tolist(), "steps": []}
        for t in range(steps):
            qb, vb = d.qpos.tolist(), d.qvel.tolist()
            act = rng.uniform(-1.0, 1.0, size=6)
            _, r, _, _, _ = env.step(act)
            st = {"q_before": qb, "v_before": vb, "act": act.tolist(),
                  "q_after": d.qpos.tolist(), "v_after": d.qvel.tolist(), "reward": float(r)}
            if ep == 0 and t < 10:
                qq, vv, rr = fx40.step(to_q40(qb), to_q40(vb), to_q40(act))
                st["py_q40_q"] = qq; st["py_q40_v"] = vv; st["py_q40_r"] = rr
            rec["steps"].append(st)
        ref["continuous_random"].append(rec)

    for ep in range(disc_rollouts):
        env.reset(seed=100 + ep)
        rec = {"seed": 100 + ep, "init_qpos": d.qpos.tolist(), "init_qvel": d.qvel.tolist(), "steps": []}
        for t in range(steps):
            qb, vb = d.qpos.tolist(), d.qvel.tolist()
            act_i = rng.integers(-1, 2, size=6)
            _, r, _, _, _ = env.step(act_i.astype(np.float64))
            rec["steps"].append({"q_before": qb, "v_before": vb, "act_int": act_i.tolist(),
                                 "q_after": d.qpos.tolist(), "v_after": d.qvel.tolist(), "reward": float(r)})
        ref["discrete_random"].append(rec)

    offs = [1, 2, 1, 3, 3, 0]; wids = [1, 1, 2, 3, 3, 3]
    lo_v = [0, -1, -1, -1, -1, 0]; hi_v = [1, 0, 1, 1, 1, 1]
    for ep in range(gait_rollouts):
        env.reset(seed=200 + ep)
        rec = {"seed": 200 + ep, "init_qpos": d.qpos.tolist(), "init_qvel": d.qvel.tolist(), "steps": []}
        for t in range(steps):
            qb, vb = d.qpos.tolist(), d.qvel.tolist()
            phi = t % 4
            act_i = [lo_v[j] if ((phi + offs[j]) % 4) < wids[j] else hi_v[j] for j in range(6)]
            _, r, _, _, _ = env.step(np.array(act_i, dtype=np.float64))
            rec["steps"].append({"q_before": qb, "v_before": vb, "act_int": act_i,
                                 "q_after": d.qpos.tolist(), "v_after": d.qvel.tolist(), "reward": float(r)})
        ref["periodic_gait"].append(rec)
    env.close()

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
    parser.add_argument("--sweep", action="store_true", help="Run Q16..Q40 and float64 precision sweep")
    parser.add_argument("--rollouts", type=int, default=20, help="Continuous random rollouts")
    parser.add_argument("--steps", type=int, default=100, help="Steps per rollout")
    args = parser.parse_args()

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    print(f"Reference versions: MuJoCo {mujoco.__version__}, Gymnasium {gym.__version__}")

    with tempfile.TemporaryDirectory() as workdir:
        os.chdir(workdir)
        if args.sweep:
            print("\n=== Precision sweep (5 rollouts x 50 steps) ===")
            run_precision_sweep(rollouts=5, steps=50)
        print("\n=== Emitted Muro Elixir vs real MuJoCo HalfCheetah-v5 ===")
        run_muro_elixir_fidelity(repo_root, cont_rollouts=args.rollouts, steps=args.steps)


if __name__ == "__main__":
    main()
