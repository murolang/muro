#!/usr/bin/env python3
"""MuJoCo 4.2.0 / Gymnasium 1.4.0 Hopper-v5 fidelity harness for examples/rl_hopper.muro.

Compares real MuJoCo Hopper-v5 rollouts against:
  1. MuJoCo's own 1e-15 initial-state perturbation Lyapunov sensitivity baseline
     (always-on by default, or standalone via --lyapunov --skip-elixir).
  2. The exact MuJoCo-faithful planar float64 formulation (--sweep, 10 rollouts x 100 steps).
  3. A fixed-point precision sweep across Q16, Q20, Q24, Q28, Q32, Q36, Q40 (--sweep).
  4. The actual Muro-emitted Elixir module compiled from examples/rl_hopper.muro
     across continuous random [-1, 1]^3, discrete random {-1, 0, +1}^3, and
     healthy-terminated rollouts, with full-suite Python Q40 0-ULP cross-checking
     and exact health-predicate verification on every compared step (skip via --skip-elixir).
  5. Optional Muro-emitted Rust (-O) 0-ULP bit-exactness and throughput check (--rust-check).
  6. Optional Phase 2 formal-verification diagnostics (--phase2-diagnostics):
     direct free-space 6x6 LDL^T interval expansion, translation-invariant
     midpoint-preconditioned Rump contraction factors and multi-step free-flight
     box survival, and 11x11 single-step Jacobian norms on both zero-control drop
     and the 1000-step synthesized hopping trajectory.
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


class HopperFloat64:
    """Exact 2D planar float64 formulation of Gymnasium Hopper-v5."""

    def __init__(self, m):
        self.h = float(m.opt.timestep)
        self.frame_skip = 4
        self.grav_up = float(-m.opt.gravity[2])
        self.margin_con = 0.002
        self.imp_con = 0.8
        self.K_con = 1.0 / (0.8 * 0.8 * 0.02 * 0.02)
        self.B_con = 2.0 / (0.8 * 0.02)
        self.dmin_lim = 0.9
        self.dmax_lim = 0.95
        self.ddiff_lim = 0.05
        self.w_lim = 0.001
        self.K_lim = 1.0 / (0.95 * 0.95 * 0.02 * 0.02)
        self.B_lim = 2.0 / (0.95 * 0.02)
        self.ctrl_w = 0.001
        self.inv_dt = 1.0 / (self.h * self.frame_skip)

        self.mass = [float(m.body_mass[b]) for b in range(1, 5)]
        self.Iyy = []
        for b in range(1, 5):
            R = np.zeros(9)
            mujoco.mju_quat2Mat(R, m.body_iquat[b])
            R = R.reshape(3, 3)
            self.Iyy.append(float((R @ np.diag(m.body_inertia[b]) @ R.T)[1, 1]))
        self.invw0 = [float(m.body_invweight0[b, 0]) for b in range(1, 5)]
        self.dof_invw0 = [float(m.dof_invweight0[j]) for j in range(6)]
        self.damping = [float(m.dof_damping[j]) for j in range(6)]
        self.armature = [float(m.dof_armature[j]) for j in range(6)]
        self.jnt_range = [(float(m.jnt_range[j, 0]), float(m.jnt_range[j, 1])) for j in range(6)]
        self.gear = [float(m.actuator_gear[a, 0]) for a in range(3)]

        jpos = [
            (0.0, 0.0),
            (float(m.jnt_pos[3, 0]), float(m.jnt_pos[3, 2])),
            (float(m.jnt_pos[4, 0]), float(m.jnt_pos[4, 2])),
            (float(m.jnt_pos[5, 0]), float(m.jnt_pos[5, 2])),
        ]
        self.a_off = [
            (0.0, 0.0),
            (float(m.body_pos[2, 0] + m.jnt_pos[3, 0]), float(m.body_pos[2, 2] + m.jnt_pos[3, 2])),
            (
                float(m.body_pos[3, 0] + m.jnt_pos[4, 0] - m.jnt_pos[3, 0]),
                float(m.body_pos[3, 2] + m.jnt_pos[4, 2] - m.jnt_pos[3, 2]),
            ),
            (
                float(m.body_pos[4, 0] + m.jnt_pos[5, 0] - m.jnt_pos[4, 0]),
                float(m.body_pos[4, 2] + m.jnt_pos[5, 2] - m.jnt_pos[4, 2]),
            ),
        ]
        self.com_off = [
            (float(m.body_ipos[b + 1, 0]) - jpos[b][0], float(m.body_ipos[b + 1, 2]) - jpos[b][1])
            for b in range(4)
        ]
        self.capsules = []
        for g in range(1, 5):
            b = int(m.geom_bodyid[g]) - 1
            pos = m.geom_pos[g]
            R = np.zeros(9)
            mujoco.mju_quat2Mat(R, m.geom_quat[g])
            R = R.reshape(3, 3)
            hl = float(m.geom_size[g, 1])
            rad = float(m.geom_size[g, 0])
            mu_g = max(float(m.geom_friction[0, 0]), float(m.geom_friction[g, 0]))
            p1 = pos + hl * R[:, 2]
            p2 = pos - hl * R[:, 2]
            e1 = (float(p1[0]) - jpos[b][0], float(p1[2]) - jpos[b][1])
            e2 = (float(p2[0]) - jpos[b][0], float(p2[2]) - jpos[b][1])
            diagA = 2.0 * mu_g * mu_g * (1.0 + mu_g * mu_g) * self.invw0[b]
            D_fl = 1.0 / (0.25 * diagA)
            self.capsules.append((b, rad, mu_g, D_fl, e1, e2))

    def _imp_lim(self, ap):
        if ap >= self.w_lim:
            return self.dmax_lim
        if ap <= 0.0:
            return self.dmin_lim
        x = ap / self.w_lim
        y = 2.0 * x * x if x <= 0.5 else 1.0 - 2.0 * ((1.0 - x) ** 2)
        return self.dmin_lim + y * self.ddiff_lim

    def _point_jac(self, b, px, pz, ax, az):
        jx = np.zeros(6)
        jz = np.zeros(6)
        jx[0] = 1.0
        jz[1] = 1.0
        jx[2] = pz - az[0]
        jz[2] = ax[0] - px
        for k in range(1, b + 1):
            jx[k + 2] = az[k] - pz
            jz[k + 2] = px - ax[k]
        return jx, jz

    def _body_jth(self, b):
        jth = np.zeros(6)
        jth[2] = 1.0
        for k in range(1, b + 1):
            jth[k + 2] = -1.0
        return jth

    def _seg_seg_closest(self, a0, a1, b0, b1):
        ux, uz = a1[0] - a0[0], a1[1] - a0[1]
        vx, vz = b1[0] - b0[0], b1[1] - b0[1]
        wx, wz = a0[0] - b0[0], a0[1] - b0[1]
        a = ux * ux + uz * uz
        b = ux * vx + uz * vz
        c = vx * vx + vz * vz
        d = ux * wx + uz * wz
        e = vx * wx + vz * wz
        D = a * c - b * b
        if D < 1e-18:
            sN = 0.0; sD = 1.0; tN = e; tD = c
        else:
            sN = b * e - c * d; tN = a * e - b * d; sD = D; tD = D
            if sN < 0.0:
                sN = 0.0; tN = e; tD = c
            elif sN > sD:
                sN = sD; tN = e + b; tD = c
        if tN < 0.0:
            tN = 0.0
            if -d < 0.0: sN = 0.0
            elif -d > a: sN = sD
            else: sN = -d; sD = a
        elif tN > tD:
            tN = tD
            if (-d + b) < 0.0: sN = 0.0
            elif (-d + b) > a: sN = sD
            else: sN = -d + b; sD = a
        sc = 0.0 if abs(sN) < 1e-18 else sN / sD
        tc = 0.0 if abs(tN) < 1e-18 else tN / tD
        return (a0[0] + sc * ux, a0[1] + sc * uz), (b0[0] + tc * vx, b0[1] + tc * vz)

    def forward_acc(self, qpos, qvel, ctrl, newton_iters=12, ls_iters=12):
        ax = np.zeros(4); az = np.zeros(4); th = np.zeros(4)
        cth = np.zeros(4); sth = np.zeros(4); cx = np.zeros(4); cz = np.zeros(4)
        for b in range(4):
            if b == 0:
                ax[0] = qpos[0]; az[0] = qpos[1]; th[0] = qpos[2]
            else:
                p = b - 1; lx, lz = self.a_off[b]
                ax[b] = ax[p] + cth[p] * lx + sth[p] * lz
                az[b] = az[p] - sth[p] * lx + cth[p] * lz
                th[b] = th[p] - qpos[b + 2]
            cth[b] = math.cos(th[b]); sth[b] = math.sin(th[b])
            ix, iz = self.com_off[b]
            cx[b] = ax[b] + cth[b] * ix + sth[b] * iz
            cz[b] = az[b] - sth[b] * ix + cth[b] * iz

        M = np.diag(self.armature)
        for b in range(4):
            jx, jz = self._point_jac(b, cx[b], cz[b], ax, az)
            jth = self._body_jth(b)
            M += self.mass[b] * (np.outer(jx, jx) + np.outer(jz, jz)) + self.Iyy[b] * np.outer(jth, jth)

        w = np.zeros(4); axo = np.zeros(4); azo = np.zeros(4); bias = np.zeros(6)
        for b in range(4):
            if b == 0:
                w[0] = qvel[2]; axo[0] = 0.0; azo[0] = self.grav_up
            else:
                p = b - 1; w[b] = w[p] - qvel[b + 2]
                axo[b] = axo[p] - (w[p] ** 2) * (ax[b] - ax[p])
                azo[b] = azo[p] - (w[p] ** 2) * (az[b] - az[p])
            axc = axo[b] - (w[b] ** 2) * (cx[b] - ax[b])
            azc = azo[b] - (w[b] ** 2) * (cz[b] - az[b])
            jx, jz = self._point_jac(b, cx[b], cz[b], ax, az)
            bias += self.mass[b] * (axc * jx + azc * jz)

        u = np.clip(ctrl, -1.0, 1.0)
        qfrc_smooth = -bias.copy()
        for j in range(3, 6):
            qfrc_smooth[j] += self.gear[j - 3] * u[j - 3] - self.damping[j] * qvel[j]

        qacc_smooth = np.linalg.solve(M, qfrc_smooth)
        rows = []
        for j in range(3, 6):
            lo, hi = self.jnt_range[j]
            dlo = qpos[j] - lo; dhi = hi - qpos[j]
            if dlo < 0.0:
                imp = self._imp_lim(-dlo)
                D = 1.0 / (((1.0 - imp) / imp) * self.dof_invw0[j])
                J = np.zeros(6); J[j] = 1.0
                rows.append((J, D, -self.B_lim * qvel[j] - self.K_lim * imp * dlo))
            elif dhi < 0.0:
                imp = self._imp_lim(-dhi)
                D = 1.0 / (((1.0 - imp) / imp) * self.dof_invw0[j])
                J = np.zeros(6); J[j] = -1.0
                rows.append((J, D, self.B_lim * qvel[j] - self.K_lim * imp * dhi))

        world_caps = []
        for b, rad, mu_g, D_fl, (x1, z1), (x2, z2) in self.capsules:
            p1x = ax[b] + cth[b] * x1 + sth[b] * z1
            p1z = az[b] - sth[b] * x1 + cth[b] * z1
            p2x = ax[b] + cth[b] * x2 + sth[b] * z2
            p2z = az[b] - sth[b] * x2 + cth[b] * z2
            world_caps.append((b, rad, (p1x, p1z), (p2x, p2z)))
            for px, pz in ((p1x, p1z), (p2x, p2z)):
                dist = pz - rad
                if dist < self.margin_con:
                    eff = dist - self.margin_con
                    kimpd = self.K_con * self.imp_con * eff
                    jx, jn = self._point_jac(b, px, 0.5 * dist, ax, az)
                    j0 = jn - mu_g * jx; j1 = jn + mu_g * jx
                    rows.append((j0, D_fl, -self.B_con * float(np.dot(j0, qvel)) - kimpd))
                    rows.append((j1, D_fl, -self.B_con * float(np.dot(j1, qvel)) - kimpd))
                    rows.append((jn, 2.0 * D_fl, -self.B_con * float(np.dot(jn, qvel)) - kimpd))

        for i1, i2 in ((0, 2), (0, 3), (1, 3)):
            b1, r1, a0, a1 = world_caps[i1]
            b2, r2, c0, c1 = world_caps[i2]
            pA, pB = self._seg_seg_closest(a0, a1, c0, c1)
            dx = pB[0] - pA[0]; dz = pB[1] - pA[1]
            sep = math.hypot(dx, dz)
            dist = sep - (r1 + r2)
            if dist < self.margin_con and sep > 1e-12:
                nx = dx / sep; nz = dz / sep
                mx = 0.5 * (pA[0] + pB[0]) + 0.5 * (r1 - r2) * nx
                mz = 0.5 * (pA[1] + pB[1]) + 0.5 * (r1 - r2) * nz
                jx1, jz1 = self._point_jac(b1, mx, mz, ax, az)
                jx2, jz2 = self._point_jac(b2, mx, mz, ax, az)
                jn = nx * (jx2 - jx1) + nz * (jz2 - jz1)
                D_sc = 1.0 / (0.25 * (self.invw0[b1] + self.invw0[b2]))
                eff = dist - self.margin_con
                aref = -self.B_con * float(np.dot(jn, qvel)) - self.K_con * self.imp_con * eff
                rows.append((jn, D_sc, aref))

        qacc = qacc_smooth.copy()
        if rows:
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
                    p1 = dMa + a * dMd; p2 = dMd
                    for Di, r0, jda in res:
                        ra = r0 + a * jda
                        if ra < 0.0:
                            dj = Di * jda
                            p1 += dj * ra; p2 += dj * jda
                    return p1, p2

                if phi(1.0)[0] <= 0.0:
                    alpha = 1.0
                else:
                    lo, hi, alpha = 0.0, 1.0, 0.5
                    for _ in range(ls_iters):
                        p1, p2 = phi(alpha)
                        if abs(p1) < 1e-15 or (hi - lo) < 1e-14:
                            break
                        if p1 < 0.0: lo = alpha
                        else: hi = alpha
                        mid = 0.5 * (lo + hi)
                        cand = alpha - p1 / p2 if p2 > 0.0 else mid
                        alpha = cand if (lo < cand < hi) else mid
                qacc = qacc + alpha * da
        return qacc

    def substep(self, qpos, qvel, ctrl):
        h = self.h
        a0 = self.forward_acc(qpos, qvel, ctrl)
        q1 = qpos + 0.5 * h * qvel; v1 = qvel + 0.5 * h * a0
        a1 = self.forward_acc(q1, v1, ctrl)
        q2 = qpos + 0.5 * h * v1;   v2 = qvel + 0.5 * h * a1
        a2 = self.forward_acc(q2, v2, ctrl)
        q3 = qpos + h * v2;         v3 = qvel + h * a2
        a3 = self.forward_acc(q3, v3, ctrl)
        q_new = qpos + (h / 6.0) * (qvel + 2.0 * v1 + 2.0 * v2 + v3)
        v_new = qvel + (h / 6.0) * (a0 + 2.0 * a1 + 2.0 * a2 + a3)
        return q_new, v_new

    def is_healthy(self, qpos, qvel):
        if not (qpos[1] > 0.7): return False
        if not (-0.2 < qpos[2] < 0.2): return False
        for x in qpos[2:]:
            if not (-100.0 < x < 100.0): return False
        for x in qvel:
            if not (-100.0 < x < 100.0): return False
        return True

    def step(self, qpos, qvel, ctrl):
        x0 = qpos[0]
        q, v = qpos.copy(), qvel.copy()
        for _ in range(self.frame_skip):
            q, v = self.substep(q, v, ctrl)
        h = self.is_healthy(q, v)
        rew = (q[0] - x0) * self.inv_dt + (1.0 if h else 0.0) - self.ctrl_w * float(np.sum(np.square(ctrl)))
        return q, v, rew, h


class HopperFixed:
    """Q-bit signed fixed-point reference mirroring examples/rl_hopper.muro bit-for-bit at Q40."""

    def __init__(self, m, qbits):
        self.Q = qbits
        self.S = 1 << qbits
        self.max_u64 = 0
        S = self.S
        toQ = lambda x: int(round(x * S))
        self.HALF = S >> 1
        self.HALF_PI = toQ(math.pi / 2.0)
        self.QUARTER_PI = toQ(math.pi / 4.0)
        self.INV_FAC = {k: toQ(1.0 / math.factorial(k)) for k in range(3, 13)}

        self.H = toQ(float(m.opt.timestep))
        self.HALF_H = toQ(0.5 * float(m.opt.timestep))
        self.H_OVER_6 = toQ(float(m.opt.timestep) / 6.0)
        self.frame_skip = 4
        self.GRAV_UP = toQ(float(-m.opt.gravity[2]))
        self.MARGIN_CON = toQ(0.002)
        self.KIMP_CON = toQ(3125.0)
        self.B_CON = toQ(125.0)
        self.DMIN_LIM = toQ(0.9)
        self.DMAX_LIM = toQ(0.95)
        self.DDIFF_LIM = self.DMAX_LIM - self.DMIN_LIM
        self.W_LIM = toQ(0.001)
        self.K_LIM = toQ(1.0 / (0.95 * 0.95 * 0.02 * 0.02))
        self.B_LIM = toQ(2.0 / (0.95 * 0.02))
        self.CTRL_W = toQ(0.001)
        self.INV_DT = toQ(125.0)
        self.HEALTHY_Z_LO = toQ(0.7)
        self.HEALTHY_ANG = toQ(0.2)
        self.HEALTHY_STATE = toQ(100.0)
        self.DA_SCALE1 = 64 * S
        self.DA_SCALE2 = 4096 * S

        self.mass = [toQ(float(m.body_mass[b])) for b in range(1, 5)]
        self.Iyy = []
        for b in range(1, 5):
            R = np.zeros(9)
            mujoco.mju_quat2Mat(R, m.body_iquat[b])
            R = R.reshape(3, 3)
            self.Iyy.append(toQ(float((R @ np.diag(m.body_inertia[b]) @ R.T)[1, 1])))
        self.dof_invw0 = [toQ(float(m.dof_invweight0[j])) for j in range(6)]
        self.damping = [toQ(float(m.dof_damping[j])) for j in range(6)]
        self.armature = [toQ(float(m.dof_armature[j])) for j in range(6)]
        self.jnt_range = [(toQ(float(m.jnt_range[j, 0])), toQ(float(m.jnt_range[j, 1]))) for j in range(6)]
        self.gear = [toQ(float(m.actuator_gear[a, 0])) for a in range(3)]

        jpos = [(0.0, 0.0), (0.0, 0.0), (0.0, 0.25), (-0.13, 0.1)]
        self.a_off = [(0, 0), (0, toQ(-0.2)), (0, toQ(-0.45)), (0, toQ(-0.5))]
        self.com_off = [(0, 0), (0, toQ(-0.225)), (0, toQ(-0.25)), (toQ(0.065), 0)]
        self.capsules = []
        for g in range(1, 5):
            b = int(m.geom_bodyid[g]) - 1
            pos = m.geom_pos[g]
            R = np.zeros(9)
            mujoco.mju_quat2Mat(R, m.geom_quat[g])
            R = R.reshape(3, 3)
            hl = float(m.geom_size[g, 1]); rad = float(m.geom_size[g, 0])
            mu_g = max(float(m.geom_friction[0, 0]), float(m.geom_friction[g, 0]))
            p1 = pos + hl * R[:, 2]; p2 = pos - hl * R[:, 2]
            e1 = (toQ(float(p1[0]) - jpos[b][0]), toQ(float(p1[2]) - jpos[b][1]))
            e2 = (toQ(float(p2[0]) - jpos[b][0]), toQ(float(p2[2]) - jpos[b][1]))
            diagA = 2.0 * mu_g * mu_g * (1.0 + mu_g * mu_g) * float(m.body_invweight0[b + 1, 0])
            D_fl = toQ(1.0 / (0.25 * diagA))
            self.capsules.append((b, toQ(rad), toQ(mu_g), D_fl, e1, e2))

        self.self_pairs = []
        for i1, i2 in ((0, 2), (0, 3), (1, 3)):
            rsum = float(m.geom_size[i1 + 1, 0] + m.geom_size[i2 + 1, 0])
            D_sc = 1.0 / (0.25 * (float(m.body_invweight0[i1 + 1, 0]) + float(m.body_invweight0[i2 + 1, 0])))
            rsum_m = rsum + 0.002
            half_rdiff = 0.5 * (float(m.geom_size[i1 + 1, 0]) - float(m.geom_size[i2 + 1, 0]))
            self.self_pairs.append((i1, i2, toQ(rsum), toQ(rsum_m), toQ(rsum_m * rsum_m), toQ(D_sc), toQ(half_rdiff)))

    def mul(self, a, b):
        if a == 0 or b == 0: return 0
        ma = -a if a < 0 else a
        mb = -b if b < 0 else b
        res = (ma * mb) >> self.Q
        if self.Q == 40 and res > self.max_u64:
            self.max_u64 = res
        return -res if ((a < 0) ^ (b < 0)) else res

    def div(self, a, b):
        if a == 0 or b == 0: return 0
        ma = -a if a < 0 else a
        mb = -b if b < 0 else b
        res = (ma << self.Q) // mb
        if self.Q == 40:
            peak = max(res, mb << 1)
            if peak > self.max_u64:
                self.max_u64 = peak
        return -res if ((a < 0) ^ (b < 0)) else res

    def half(self, a):
        return (a >> 1) if a >= 0 else -((-a) >> 1)

    def shr(self, a, k):
        return (a >> k) if a >= 0 else -((-a) >> k)

    def sqrt_small(self, x, hi_init):
        if x <= 0: return 0
        lo = 0; hi = hi_init
        for _ in range(40):
            if not (lo < hi):
                break
            mid = (lo + hi + 1) >> 1
            if self.mul(mid, mid) <= x:
                lo = mid
            else:
                hi = mid - 1
        return lo

    def sincos(self, th):
        if th < 0:
            s, c = self.sincos(-th)
            return -s, c
        k = (th + self.QUARTER_PI) // self.HALF_PI
        r = th - k * self.HALF_PI
        x2 = self.mul(r, r)
        x3 = self.mul(x2, r); x5 = self.mul(x3, x2); x7 = self.mul(x5, x2); x9 = self.mul(x7, x2)
        x4 = self.mul(x2, x2); x6 = self.mul(x4, x2); x8 = self.mul(x6, x2); x10 = self.mul(x8, x2)
        s0 = (
            r - self.mul(x3, self.INV_FAC[3]) + self.mul(x5, self.INV_FAC[5])
            - self.mul(x7, self.INV_FAC[7]) + self.mul(x9, self.INV_FAC[9])
            - self.mul(self.mul(x9, x2), self.INV_FAC[11])
        )
        c0 = (
            self.S - self.half(x2) + self.mul(x4, self.INV_FAC[4])
            - self.mul(x6, self.INV_FAC[6]) + self.mul(x8, self.INV_FAC[8])
            - self.mul(x10, self.INV_FAC[10]) + self.mul(self.mul(x10, x2), self.INV_FAC[12])
        )
        q = k & 3
        if q == 0: return s0, c0
        if q == 1: return c0, -s0
        if q == 2: return -s0, -c0
        return -c0, s0

    def _imp_lim(self, ap):
        if ap >= self.W_LIM: return self.DMAX_LIM
        if ap == 0: return self.DMIN_LIM
        x = self.div(ap, self.W_LIM)
        if x <= self.HALF:
            y = self.mul(x, x) << 1
        else:
            t = self.S - x
            y = self.S - (self.mul(t, t) << 1)
        return self.DMIN_LIM + self.mul(y, self.DDIFF_LIM)

    def _seg_seg_closest(self, a0, a1, b0, b1):
        ux = a1[0] - a0[0]; uz = a1[1] - a0[1]
        vx = b1[0] - b0[0]; vz = b1[1] - b0[1]
        wx = a0[0] - b0[0]; wz = a0[1] - b0[1]
        a = self.mul(ux, ux) + self.mul(uz, uz)
        b = self.mul(ux, vx) + self.mul(uz, vz)
        c = self.mul(vx, vx) + self.mul(vz, vz)
        d = self.mul(ux, wx) + self.mul(uz, wz)
        e = self.mul(vx, wx) + self.mul(vz, wz)
        D = self.mul(a, c) - self.mul(b, b)
        if D <= 1:
            sN = 0; sD = self.S; tN = e; tD = c
        else:
            s0 = self.mul(b, e) - self.mul(c, d)
            if s0 < 0:
                sN = 0; sD = D; tN = e; tD = c
            elif D < s0:
                sN = D; sD = D; tN = e + b; tD = c
            else:
                sN = s0; sD = D; tN = self.mul(a, e) - self.mul(b, d); tD = D
        if tN < 0:
            negD = -d
            if negD < 0:
                return a0, b0
            elif a < negD:
                return (a0[0] + ux, a0[1] + uz), b0
            else:
                sc = self.div(negD, a)
                return (a0[0] + self.mul(sc, ux), a0[1] + self.mul(sc, uz)), b0
        elif tD < tN:
            num = -d + b
            qEnd = (b0[0] + vx, b0[1] + vz)
            if num < 0:
                return a0, qEnd
            elif a < num:
                return (a0[0] + ux, a0[1] + uz), qEnd
            else:
                sc = self.div(num, a)
                return (a0[0] + self.mul(sc, ux), a0[1] + self.mul(sc, uz)), qEnd
        sc = 0 if sN == 0 else self.div(sN, sD)
        tc = 0 if tN == 0 else self.div(tN, tD)
        return (a0[0] + self.mul(sc, ux), a0[1] + self.mul(sc, uz)), (b0[0] + self.mul(tc, vx), b0[1] + self.mul(tc, vz))

    def _point_jac(self, b, px, pz, ax, az):
        S = self.S
        jx = [S, 0, pz - az[0], 0, 0, 0]
        jz = [0, S, ax[0] - px, 0, 0, 0]
        for k in range(1, b + 1):
            jx[k + 2] = az[k] - pz
            jz[k + 2] = px - ax[k]
        return jx, jz

    def _ldlt_solve6(self, A, rhs):
        S = self.S; mul = self.mul; div = self.div
        L = [[0] * 6 for _ in range(6)]
        D = [0] * 6
        for j in range(6):
            Lj = L[j]
            s = 0
            for k in range(j):
                s += mul(mul(Lj[k], Lj[k]), D[k])
            dj = A[j][j] - s
            D[j] = dj
            Lj[j] = S
            for i in range(j + 1, 6):
                Li = L[i]
                s2 = 0
                for k in range(j):
                    s2 += mul(mul(Li[k], Lj[k]), D[k])
                Li[j] = div(A[i][j] - s2, dj)
        y = [0] * 6
        for i in range(6):
            Li = L[i]; s = 0
            for k in range(i):
                s += mul(Li[k], y[k])
            y[i] = rhs[i] - s
        z = [div(y[i], D[i]) for i in range(6)]
        x = [0] * 6
        for i in range(5, -1, -1):
            s = 0
            for k in range(i + 1, 6):
                s += mul(L[k][i], x[k])
            x[i] = z[i] - s
        return x

    def forward_acc(self, qpos, qvel, ctrl):
        S = self.S; mul = self.mul; div = self.div; half = self.half
        ax = [0]*4; az = [0]*4; th = [0]*4; cth = [0]*4; sth = [0]*4; cx = [0]*4; cz = [0]*4
        for b in range(4):
            if b == 0:
                ax[0] = qpos[0]; az[0] = qpos[1]; th[0] = qpos[2]
            else:
                p = b - 1; lx, lz = self.a_off[b]
                ax[b] = ax[p] + mul(cth[p], lx) + mul(sth[p], lz)
                az[b] = az[p] + mul(cth[p], lz) - mul(sth[p], lx)
                th[b] = th[p] - qpos[b + 2]
            sth[b], cth[b] = self.sincos(th[b])
            ix, iz = self.com_off[b]
            cx[b] = ax[b] + mul(cth[b], ix) + mul(sth[b], iz)
            cz[b] = az[b] + mul(cth[b], iz) - mul(sth[b], ix)

        M = [[self.armature[i] if i == j else 0 for j in range(6)] for i in range(6)]
        for b in range(4):
            jx, jz = self._point_jac(b, cx[b], cz[b], ax, az)
            jth = [0, 0, S, -S if b >= 1 else 0, -S if b >= 2 else 0, -S if b >= 3 else 0]
            mb = self.mass[b]; ib = self.Iyy[b]
            # Match Muro's exact addition order: rank1(mb, jx), then rank1(mb, jz), then rank1(ib, jth)
            for vec, w_val in ((jx, mb), (jz, mb), (jth, ib)):
                for i in range(6):
                    wi = mul(w_val, vec[i])
                    Mi = M[i]
                    for j in range(6):
                        Mi[j] += mul(wi, vec[j])

        w = [0]*4; axo = [0]*4; azo = [0]*4; bias = [0]*6
        for b in range(4):
            if b == 0:
                w[0] = qvel[2]; axo[0] = 0; azo[0] = self.GRAV_UP
            else:
                p = b - 1; w[b] = w[p] - qvel[b + 2]
                wp2 = mul(w[p], w[p])
                axo[b] = axo[p] - mul(wp2, ax[b] - ax[p])
                azo[b] = azo[p] - mul(wp2, az[b] - az[p])
            wb2 = mul(w[b], w[b])
            axc = axo[b] - mul(wb2, cx[b] - ax[b])
            azc = azo[b] - mul(wb2, cz[b] - az[b])
            jx, jz = self._point_jac(b, cx[b], cz[b], ax, az)
            mx = mul(self.mass[b], axc); mz = mul(self.mass[b], azc)
            for i in range(6):
                bias[i] = (bias[i] + mul(mx, jx[i])) + mul(mz, jz[i])

        qfrc_smooth = [-bias[i] for i in range(6)]
        for j in range(3, 6):
            c = ctrl[j - 3]
            u = -S if c < -S else (S if c > S else c)
            qfrc_smooth[j] = mul(u, self.gear[j - 3]) - qvel[j] - bias[j]

        qacc_smooth = self._ldlt_solve6(M, qfrc_smooth)
        rows = []
        # Match Muro's exact ccons order: limits 3, 4, 5 prepended -> head has later ones first
        for j in range(3, 6):
            lo, hi = self.jnt_range[j]
            dlo = qpos[j] - lo; dhi = hi - qpos[j]
            if dlo < 0:
                imp = self._imp_lim(-dlo)
                rN = mul(div(S - imp, imp), self.dof_invw0[j])
                D_val = 0 if rN == 0 else div(S, rN)
                J = [0]*6; J[j] = S
                rows.insert(0, (J, D_val, -mul(qvel[j], self.B_LIM) - mul(mul(dlo, imp), self.K_LIM)))
            elif dhi < 0:
                imp = self._imp_lim(-dhi)
                rN = mul(div(S - imp, imp), self.dof_invw0[j])
                D_val = 0 if rN == 0 else div(S, rN)
                J = [0]*6; J[j] = -S
                rows.insert(0, (J, D_val, mul(qvel[j], self.B_LIM) - mul(mul(dhi, imp), self.K_LIM)))

        def vdot(a, b):
            return (mul(a[0], b[0]) + mul(a[1], b[1]) + mul(a[2], b[2])) + (
                mul(a[3], b[3]) + mul(a[4], b[4]) + mul(a[5], b[5])
            )

        def mvec(A, v):
            return [vdot(A[i], v) for i in range(6)]

        world_caps = []
        for b, rad, mu_g, D_fl, (x1, z1), (x2, z2) in self.capsules:
            p1x = ax[b] + mul(cth[b], x1) + mul(sth[b], z1)
            p1z = az[b] + mul(cth[b], z1) - mul(sth[b], x1)
            p2x = ax[b] + mul(cth[b], x2) + mul(sth[b], z2)
            p2z = az[b] + mul(cth[b], z2) - mul(sth[b], x2)
            world_caps.append((b, (p1x, p1z), (p2x, p2z)))
            for px, pz in ((p1x, p1z), (p2x, p2z)):
                dist = pz - rad
                if dist < self.MARGIN_CON:
                    kimpd = mul(dist - self.MARGIN_CON, self.KIMP_CON)
                    jx, jn = self._point_jac(b, px, half(dist), ax, az)
                    muJx = [mul(mu_g, x) for x in jx]
                    j0 = [jn[i] - muJx[i] for i in range(6)]
                    j1 = [jn[i] + muJx[i] for i in range(6)]
                    rows.insert(0, (j0, D_fl, -mul(vdot(j0, qvel), self.B_CON) - kimpd))
                    rows.insert(0, (j1, D_fl, -mul(vdot(j1, qvel), self.B_CON) - kimpd))
                    rows.insert(0, (jn, 2 * D_fl, -mul(vdot(jn, qvel), self.B_CON) - kimpd))

        for i1, i2, rsum, rsum_m, rsum_m2, D_sc, half_rdiff in self.self_pairs:
            b1, a0, a1 = world_caps[i1]
            b2, c0, c1 = world_caps[i2]
            pA, pB = self._seg_seg_closest(a0, a1, c0, c1)
            dx = pB[0] - pA[0]; dz = pB[1] - pA[1]
            sep2 = mul(dx, dx) + mul(dz, dz)
            if sep2 < rsum_m2 and sep2 != 0:
                sep = self.sqrt_small(sep2, rsum_m)
                if sep != 0:
                    dist = sep - rsum
                    if dist < self.MARGIN_CON:
                        nx = div(dx, sep); nz = div(dz, sep)
                        mx = half(pA[0] + pB[0]) + mul(half_rdiff, nx)
                        mz = half(pA[1] + pB[1]) + mul(half_rdiff, nz)
                        jx1, jz1 = self._point_jac(b1, mx, mz, ax, az)
                        jx2, jz2 = self._point_jac(b2, mx, mz, ax, az)
                        jn = [mul(nx, jx2[i] - jx1[i]) + mul(nz, jz2[i] - jz1[i]) for i in range(6)]
                        rows.insert(
                            0,
                            (jn, D_sc, -mul(vdot(jn, qvel), self.B_CON) - mul(dist - self.MARGIN_CON, self.KIMP_CON)),
                        )

        qacc = list(qacc_smooth)
        if rows:
            for _ in range(12):
                g = mvec(M, [qacc[i] - qacc_smooth[i] for i in range(6)])
                H = [list(r) for r in M]
                for J, D_val, aref in rows:
                    r = vdot(J, qacc) - aref
                    if r < 0:
                        dr = mul(D_val, r)
                        for i in range(6):
                            g[i] += mul(dr, J[i])
                            wJ = mul(D_val, J[i])
                            Hi = H[i]
                            for j in range(6):
                                Hi[j] += mul(wJ, J[j])
                if max(abs(x) for x in g) <= 2:
                    break
                da = self._ldlt_solve6(H, [-x for x in g])
                mx_da = max(abs(x) for x in da)
                if mx_da > self.DA_SCALE2:
                    da_out = [self.shr(x, 16) for x in da]
                elif mx_da > self.DA_SCALE1:
                    da_out = [self.shr(x, 8) for x in da]
                else:
                    da_out = da
                dMd = vdot(da_out, mvec(M, da))
                dMa = vdot(da_out, mvec(M, [qacc[i] - qacc_smooth[i] for i in range(6)]))
                res = [(mul(D_val, vdot(J, da_out)), vdot(J, qacc) - aref, vdot(J, da)) for J, D_val, aref in rows]

                def phi(a):
                    p1 = dMa + mul(a, dMd); p2 = dMd
                    for dj, r0, jda in res:
                        ra = r0 + mul(a, jda)
                        if ra < 0:
                            p1 += mul(dj, ra); p2 += mul(dj, jda)
                    return p1, p2

                p1_1, _ = phi(S)
                if p1_1 <= 0:
                    alpha = S
                else:
                    lo, hi, alpha = 0, S, self.HALF
                    for _ in range(12):
                        p1, p2 = phi(alpha)
                        if p1 == 0 or abs(hi - lo) <= 1:
                            break
                        lo2 = alpha if p1 < 0 else lo
                        hi2 = hi if p1 < 0 else alpha
                        mid = half(lo2 + hi2)
                        cand = (alpha - div(p1, p2)) if p2 > 0 else mid
                        alpha = cand if (lo2 < cand < hi2) else mid
                        lo, hi = lo2, hi2
                qacc = [qacc[i] + mul(alpha, da[i]) for i in range(6)]
        return qacc

    def substep(self, qpos, qvel, ctrl):
        mul = self.mul; H = self.H; HH = self.HALF_H; H6 = self.H_OVER_6
        a0 = self.forward_acc(qpos, qvel, ctrl)
        q1 = [qpos[i] + mul(HH, qvel[i]) for i in range(6)]
        v1 = [qvel[i] + mul(HH, a0[i]) for i in range(6)]
        a1 = self.forward_acc(q1, v1, ctrl)
        q2 = [qpos[i] + mul(HH, v1[i]) for i in range(6)]
        v2 = [qvel[i] + mul(HH, a1[i]) for i in range(6)]
        a2 = self.forward_acc(q2, v2, ctrl)
        q3 = [qpos[i] + mul(H, v2[i]) for i in range(6)]
        v3 = [qvel[i] + mul(H, a2[i]) for i in range(6)]
        a3 = self.forward_acc(q3, v3, ctrl)
        qn = [qpos[i] + mul(H6, (qvel[i] + v3[i]) + ((v1[i] + v1[i]) + (v2[i] + v2[i]))) for i in range(6)]
        vn = [qvel[i] + mul(H6, (a0[i] + a3[i]) + ((a1[i] + a1[i]) + (a2[i] + a2[i]))) for i in range(6)]
        return qn, vn

    def is_healthy(self, qpos, qvel):
        if not (self.HEALTHY_Z_LO < qpos[1]): return False
        if not (abs(qpos[2]) < self.HEALTHY_ANG): return False
        for i in range(3, 6):
            if not (abs(qpos[i]) < self.HEALTHY_STATE): return False
        for i in range(6):
            if not (abs(qvel[i]) < self.HEALTHY_STATE): return False
        return True

    def step(self, qpos, qvel, ctrl):
        x0 = qpos[0]
        q, v = list(qpos), list(qvel)
        for _ in range(self.frame_skip):
            q, v = self.substep(q, v, ctrl)
        h = self.is_healthy(q, v)
        fwd = self.mul(q[0] - x0, self.INV_DT)
        cc = self.mul(self.mul(ctrl[0], ctrl[0]) + self.mul(ctrl[1], ctrl[1]) + self.mul(ctrl[2], ctrl[2]), self.CTRL_W)
        rew = (fwd + (self.S if h else 0)) - cc
        return q, v, rew, h


class Interval:
    """Float64 interval arithmetic for Phase 2 free-space box diagnostics."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = float(lo)
        self.hi = float(lo if hi is None else hi)

    def __add__(self, other):
        if not isinstance(other, Interval): other = Interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __radd__(self, other): return Interval(other) + self

    def __sub__(self, other):
        if not isinstance(other, Interval): other = Interval(other)
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __rsub__(self, other): return Interval(other) - self
    def __neg__(self): return Interval(-self.hi, -self.lo)

    def __mul__(self, other):
        if not isinstance(other, Interval): other = Interval(other)
        ps = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return Interval(min(ps), max(ps))

    def __rmul__(self, other): return Interval(other) * self

    def __truediv__(self, other):
        if not isinstance(other, Interval): other = Interval(other)
        if other.lo <= 0.0 <= other.hi:
            raise ZeroDivisionError(f"division by interval crossing zero: [{other.lo}, {other.hi}]")
        return self * Interval(1.0 / other.hi, 1.0 / other.lo)

    def width(self): return self.hi - self.lo


def iv_sin(iv):
    a, b = iv.lo, iv.hi
    if b - a >= 2.0 * math.pi: return Interval(-1.0, 1.0)
    vals = [math.sin(a), math.sin(b)]
    for k in range(math.ceil((a - 0.5 * math.pi) / math.pi), math.floor((b - 0.5 * math.pi) / math.pi) + 1):
        vals.append(1.0 if k % 2 == 0 else -1.0)
    return Interval(min(vals), max(vals))


def iv_cos(iv):
    a, b = iv.lo, iv.hi
    if b - a >= 2.0 * math.pi: return Interval(-1.0, 1.0)
    vals = [math.cos(a), math.cos(b)]
    for k in range(math.ceil(a / math.pi), math.floor(b / math.pi) + 1):
        vals.append(1.0 if k % 2 == 0 else -1.0)
    return Interval(min(vals), max(vals))


def free_space_interval_step(hf64, q0, v0, ctrl, rad):
    """Propagate an axis-aligned 11D box [q0+-rad, v0+-rad] (rootx fixed) through 1 free-space RK4 env step (4 substeps)."""
    q_iv = [Interval(q0[i] - rad, q0[i] + rad) for i in range(6)]
    q_iv[0] = Interval(0.0)
    v_iv = [Interval(v0[i] - rad, v0[i] + rad) for i in range(6)]
    u = np.clip(ctrl, -1.0, 1.0)

    def iv_acc(q_in, v_in, sub, stage):
        ax = [None]*4; az = [None]*4; th = [None]*4
        cth = [None]*4; sth = [None]*4; cx = [None]*4; cz = [None]*4
        for b in range(4):
            if b == 0:
                ax[0] = q_in[0]; az[0] = q_in[1]; th[0] = q_in[2]
            else:
                p = b - 1; lx, lz = hf64.a_off[b]
                ax[b] = ax[p] + cth[p] * lx + sth[p] * lz
                az[b] = az[p] - sth[p] * lx + cth[p] * lz
                th[b] = th[p] - q_in[b + 2]
            cth[b] = iv_cos(th[b]); sth[b] = iv_sin(th[b])
            ix, iz = hf64.com_off[b]
            cx[b] = ax[b] + cth[b] * ix + sth[b] * iz
            cz[b] = az[b] - sth[b] * ix + cth[b] * iz

        def pjac(b, px, pz):
            jx = [Interval(0.0)]*6; jz = [Interval(0.0)]*6
            jx[0] = Interval(1.0); jz[1] = Interval(1.0)
            jx[2] = pz - az[0]; jz[2] = ax[0] - px
            for k in range(1, b + 1):
                jx[k + 2] = az[k] - pz; jz[k + 2] = px - ax[k]
            return jx, jz

        M = [[Interval(hf64.armature[i] if i == j else 0.0) for j in range(6)] for i in range(6)]
        for b in range(4):
            jx, jz = pjac(b, cx[b], cz[b])
            jth = [0.0, 0.0, 1.0, -1.0 if b >= 1 else 0.0, -1.0 if b >= 2 else 0.0, -1.0 if b >= 3 else 0.0]
            mb = hf64.mass[b]; ib = hf64.Iyy[b]
            for i in range(6):
                for j in range(6):
                    M[i][j] = M[i][j] + mb * (jx[i] * jx[j] + jz[i] * jz[j]) + ib * (jth[i] * jth[j])

        w = [None]*4; axo = [None]*4; azo = [None]*4; bias = [Interval(0.0)]*6
        for b in range(4):
            if b == 0:
                w[0] = v_in[2]; axo[0] = Interval(0.0); azo[0] = Interval(hf64.grav_up)
            else:
                p = b - 1; w[b] = w[p] - v_in[b + 2]
                wp2 = w[p] * w[p]
                axo[b] = axo[p] - wp2 * (ax[b] - ax[p])
                azo[b] = azo[p] - wp2 * (az[b] - az[p])
            wb2 = w[b] * w[b]
            axc = axo[b] - wb2 * (cx[b] - ax[b])
            azc = azo[b] - wb2 * (cz[b] - az[b])
            jx, jz = pjac(b, cx[b], cz[b])
            for i in range(6):
                bias[i] = bias[i] + hf64.mass[b] * (axc * jx[i] + azc * jz[i])

        qfrc = [-bias[i] for i in range(6)]
        for j in range(3, 6):
            qfrc[j] = qfrc[j] + hf64.gear[j - 3] * u[j - 3] - hf64.damping[j] * v_in[j]

        L = [[Interval(0.0)]*6 for _ in range(6)]
        D = [Interval(0.0)]*6
        for j in range(6):
            s = Interval(0.0)
            for k in range(j): s = s + (L[j][k] * L[j][k]) * D[k]
            dj = M[j][j] - s; D[j] = dj
            if dj.lo <= 0.0:
                return None, {"ok": False, "substep": sub, "stage": stage, "pivot_idx": j, "pivot_lo": dj.lo, "pivot_hi": dj.hi}
            L[j][j] = Interval(1.0)
            for i in range(j + 1, 6):
                s2 = Interval(0.0)
                for k in range(j): s2 = s2 + L[i][k] * L[j][k] * D[k]
                L[i][j] = (M[i][j] - s2) / dj
        y = [Interval(0.0)]*6
        for i in range(6):
            s = Interval(0.0)
            for k in range(i): s = s + L[i][k] * y[k]
            y[i] = qfrc[i] - s
        z = [y[i] / D[i] for i in range(6)]
        acc = [Interval(0.0)]*6
        for i in range(5, -1, -1):
            s = Interval(0.0)
            for k in range(i + 1, 6): s = s + L[k][i] * acc[k]
            acc[i] = z[i] - s
        return acc, None

    h = hf64.h
    for sub in range(1, hf64.frame_skip + 1):
        a0, err = iv_acc(q_iv, v_iv, sub, 0)
        if err: return err
        q1 = [q_iv[i] + 0.5 * h * v_iv[i] for i in range(6)]
        v1 = [v_iv[i] + 0.5 * h * a0[i] for i in range(6)]
        a1, err = iv_acc(q1, v1, sub, 1)
        if err: return err
        q2 = [q_iv[i] + 0.5 * h * v1[i] for i in range(6)]
        v2 = [v_iv[i] + 0.5 * h * a1[i] for i in range(6)]
        a2, err = iv_acc(q2, v2, sub, 2)
        if err: return err
        q3 = [q_iv[i] + h * v2[i] for i in range(6)]
        v3 = [v_iv[i] + h * a2[i] for i in range(6)]
        a3, err = iv_acc(q3, v3, sub, 3)
        if err: return err
        q_iv = [q_iv[i] + (h / 6.0) * (v_iv[i] + 2.0 * v1[i] + 2.0 * v2[i] + v3[i]) for i in range(6)]
        v_iv = [v_iv[i] + (h / 6.0) * (a0[i] + 2.0 * a1[i] + 2.0 * a2[i] + a3[i]) for i in range(6)]

    max_qw = max(q.width() for q in q_iv[1:])
    max_vw = max(v.width() for v in v_iv)
    return {"ok": True, "max_qw": max_qw, "max_vw": max_vw, "v_growth": max_vw / (2.0 * rad)}


def _exact_mass_and_qfrc(hf64, qpos, qvel, ctrl):
    """Exact translation-invariant float64 mass matrix M(q) and smooth generalized force."""
    ax = np.zeros(4); az = np.zeros(4); th = np.zeros(4)
    cth = np.zeros(4); sth = np.zeros(4); cx = np.zeros(4); cz = np.zeros(4)
    for b in range(4):
        if b == 0:
            ax[0] = 0.0; az[0] = 0.0; th[0] = qpos[2]
        else:
            p = b - 1; lx, lz = hf64.a_off[b]
            ax[b] = ax[p] + cth[p] * lx + sth[p] * lz
            az[b] = az[p] - sth[p] * lx + cth[p] * lz
            th[b] = th[p] - qpos[b + 2]
        cth[b] = math.cos(th[b]); sth[b] = math.sin(th[b])
        ix, iz = hf64.com_off[b]
        cx[b] = ax[b] + cth[b] * ix + sth[b] * iz
        cz[b] = az[b] - sth[b] * ix + cth[b] * iz

    M = np.diag(hf64.armature)
    for b in range(4):
        jx, jz = hf64._point_jac(b, cx[b], cz[b], ax, az)
        jth = hf64._body_jth(b)
        M += hf64.mass[b] * (np.outer(jx, jx) + np.outer(jz, jz)) + hf64.Iyy[b] * np.outer(jth, jth)

    w = np.zeros(4); axo = np.zeros(4); azo = np.zeros(4); bias = np.zeros(6)
    for b in range(4):
        if b == 0:
            w[0] = qvel[2]; axo[0] = 0.0; azo[0] = hf64.grav_up
        else:
            p = b - 1; w[b] = w[p] - qvel[b + 2]
            axo[b] = axo[p] - (w[p] ** 2) * (ax[b] - ax[p])
            azo[b] = azo[p] - (w[p] ** 2) * (az[b] - az[p])
        axc = axo[b] - (w[b] ** 2) * (cx[b] - ax[b])
        azc = azo[b] - (w[b] ** 2) * (cz[b] - az[b])
        jx, jz = hf64._point_jac(b, cx[b], cz[b], ax, az)
        bias += hf64.mass[b] * (axc * jx + azc * jz)

    u = np.clip(ctrl, -1.0, 1.0)
    qfrc = -bias.copy()
    for j in range(3, 6):
        qfrc[j] += hf64.gear[j - 3] * u[j - 3] - hf64.damping[j] * qvel[j]
    return M, qfrc


def _iv_mass_and_qfrc_rel(hf64, q_iv, v_iv, ctrl):
    """Translation-invariant interval M([q]) and smooth force using relative joint-to-COM offsets."""
    u = np.clip(ctrl, -1.0, 1.0)
    th = [None] * 4; cth = [None] * 4; sth = [None] * 4
    for b in range(4):
        th[b] = q_iv[2] if b == 0 else th[b - 1] - q_iv[b + 2]
        cth[b] = iv_cos(th[b]); sth[b] = iv_sin(th[b])

    dx_seg = [Interval(0.0)] * 4; dz_seg = [Interval(0.0)] * 4
    for b in range(1, 4):
        p = b - 1; lx, lz = hf64.a_off[b]
        dx_seg[p] = cth[p] * lx + sth[p] * lz
        dz_seg[p] = -sth[p] * lx + cth[p] * lz

    dx_com = [cth[b] * hf64.com_off[b][0] + sth[b] * hf64.com_off[b][1] for b in range(4)]
    dz_com = [-sth[b] * hf64.com_off[b][0] + cth[b] * hf64.com_off[b][1] for b in range(4)]

    M = [[Interval(hf64.armature[i] if i == j else 0.0) for j in range(6)] for i in range(6)]
    w = [None] * 4; axo = [None] * 4; azo = [None] * 4; bias = [Interval(0.0)] * 6
    for b in range(4):
        jx = [Interval(0.0)] * 6; jz = [Interval(0.0)] * 6
        jx[0] = Interval(1.0); jz[1] = Interval(1.0)
        rx = dx_com[b]; rz = dz_com[b]
        for k in range(b, -1, -1):
            if k < b:
                rx = rx + dx_seg[k]; rz = rz + dz_seg[k]
            if k == 0:
                jx[2] = rz; jz[2] = -rx
            else:
                jx[k + 2] = -rz; jz[k + 2] = rx
        jth = [0.0, 0.0, 1.0, -1.0 if b >= 1 else 0.0, -1.0 if b >= 2 else 0.0, -1.0 if b >= 3 else 0.0]
        mb = hf64.mass[b]; ib = hf64.Iyy[b]
        for i in range(6):
            for j in range(6):
                M[i][j] = M[i][j] + mb * (jx[i] * jx[j] + jz[i] * jz[j]) + ib * (jth[i] * jth[j])

        if b == 0:
            w[0] = v_iv[2]; axo[0] = Interval(0.0); azo[0] = Interval(hf64.grav_up)
        else:
            p = b - 1; w[b] = w[p] - v_iv[b + 2]
            wp2 = w[p] * w[p]
            axo[b] = axo[p] - wp2 * dx_seg[p]
            azo[b] = azo[p] - wp2 * dz_seg[p]
        wb2 = w[b] * w[b]
        axc = axo[b] - wb2 * dx_com[b]
        azc = azo[b] - wb2 * dz_com[b]
        for i in range(6):
            bias[i] = bias[i] + mb * (axc * jx[i] + azc * jz[i])

    qfrc = [-bias[i] for i in range(6)]
    for j in range(3, 6):
        qfrc[j] = qfrc[j] + hf64.gear[j - 3] * u[j - 3] - hf64.damping[j] * v_iv[j]
    return M, qfrc


def rump_solve_acc(hf64, q_iv, v_iv, ctrl):
    """Midpoint-preconditioned Rump interval linear solver for M([q]) * a = qfrc([q],[v]).

    Uses preconditioner R = M(q_c)^(-1), contraction factor rho = ||I - R * M([q])||_inf,
    and returns (a_iv, rho) where a_iv is None if rho >= 1.
    """
    qc = np.array([0.5 * (x.lo + x.hi) for x in q_iv])
    vc = np.array([0.5 * (x.lo + x.hi) for x in v_iv])
    Mc, bc = _exact_mass_and_qfrc(hf64, qc, vc, ctrl)
    R = np.linalg.inv(Mc)
    xc = R @ bc
    M_iv, b_iv = _iv_mass_and_qfrc_rel(hf64, q_iv, v_iv, ctrl)

    rho = 0.0
    for i in range(6):
        row_sum = 0.0
        for j in range(6):
            acc = Interval(1.0 if i == j else 0.0)
            for k in range(6):
                acc = acc - R[i, k] * M_iv[k][j]
            row_sum += max(abs(acc.lo), abs(acc.hi))
        rho = max(rho, row_sum)
    if rho >= 1.0:
        return None, rho

    res_iv = []
    for i in range(6):
        s = b_iv[i]
        for j in range(6):
            s = s - M_iv[i][j] * xc[j]
        res_iv.append(s)

    z_rad = 0.0
    for i in range(6):
        zi = Interval(0.0)
        for k in range(6):
            zi = zi + R[i, k] * res_iv[k]
        z_rad = max(z_rad, max(abs(zi.lo), abs(zi.hi)))

    delta = z_rad / (1.0 - rho)
    return [Interval(xc[i] - delta, xc[i] + delta) for i in range(6)], rho


def _min_floor_clearance_lo(hf64, q_iv):
    """Lower bound on minimum capsule-to-floor signed distance across the interval box q_iv."""
    th = [None] * 4; cth = [None] * 4; sth = [None] * 4
    ax = [None] * 4; az = [None] * 4
    for b in range(4):
        if b == 0:
            ax[0] = q_iv[0]; az[0] = q_iv[1]; th[0] = q_iv[2]
        else:
            p = b - 1; lx, lz = hf64.a_off[b]
            ax[b] = ax[p] + cth[p] * lx + sth[p] * lz
            az[b] = az[p] - sth[p] * lx + cth[p] * lz
            th[b] = th[p] - q_iv[b + 2]
        cth[b] = iv_cos(th[b]); sth[b] = iv_sin(th[b])

    min_dist = float("inf")
    for b, cap_rad, _, _, (x1, z1), (x2, z2) in hf64.capsules:
        for lx, lz in ((x1, z1), (x2, z2)):
            pz = az[b] - sth[b] * lx + cth[b] * lz
            min_dist = min(min_dist, pz.lo - cap_rad)
    return min_dist


def rump_free_flight_rollout(hf64, q0, v0, ctrl, rad, max_steps=14):
    """Propagate an 11D box via midpoint-preconditioned Rump RK4 until floor contact or failure."""
    q_iv = [Interval(q0[i] - rad, q0[i] + rad) for i in range(6)]
    q_iv[0] = Interval(0.0)
    v_iv = [Interval(v0[i] - rad, v0[i] + rad) for i in range(6)]
    h = hf64.h
    records = []
    for step in range(1, max_steps + 1):
        max_rho = 0.0
        for _ in range(hf64.frame_skip):
            a0, r0 = rump_solve_acc(hf64, q_iv, v_iv, ctrl); max_rho = max(max_rho, r0)
            if a0 is None:
                return records, {"step": step, "reason": "rump_diverge", "rho": max_rho}
            q1 = [q_iv[i] + 0.5 * h * v_iv[i] for i in range(6)]
            v1 = [v_iv[i] + 0.5 * h * a0[i] for i in range(6)]
            a1, r1 = rump_solve_acc(hf64, q1, v1, ctrl); max_rho = max(max_rho, r1)
            if a1 is None:
                return records, {"step": step, "reason": "rump_diverge", "rho": max_rho}
            q2 = [q_iv[i] + 0.5 * h * v1[i] for i in range(6)]
            v2 = [v_iv[i] + 0.5 * h * a1[i] for i in range(6)]
            a2, r2 = rump_solve_acc(hf64, q2, v2, ctrl); max_rho = max(max_rho, r2)
            if a2 is None:
                return records, {"step": step, "reason": "rump_diverge", "rho": max_rho}
            q3 = [q_iv[i] + h * v2[i] for i in range(6)]
            v3 = [v_iv[i] + h * a2[i] for i in range(6)]
            a3, r3 = rump_solve_acc(hf64, q3, v3, ctrl); max_rho = max(max_rho, r3)
            if a3 is None:
                return records, {"step": step, "reason": "rump_diverge", "rho": max_rho}
            q_iv = [q_iv[i] + (h / 6.0) * (v_iv[i] + 2.0 * v1[i] + 2.0 * v2[i] + v3[i]) for i in range(6)]
            v_iv = [v_iv[i] + (h / 6.0) * (a0[i] + 2.0 * a1[i] + 2.0 * a2[i] + a3[i]) for i in range(6)]

        min_dist = _min_floor_clearance_lo(hf64, q_iv)
        healthy = (
            q_iv[1].lo > 0.7
            and q_iv[2].lo > -0.2
            and q_iv[2].hi < 0.2
            and all(q.lo > -100.0 and q.hi < 100.0 for q in q_iv[2:])
            and all(v.lo > -100.0 and v.hi < 100.0 for v in v_iv)
        )
        free_floor = min_dist >= hf64.margin_con
        rec = {
            "step": step,
            "rho": max_rho,
            "z_lo": q_iv[1].lo,
            "z_hi": q_iv[1].hi,
            "min_floor_dist_lo": min_dist,
            "free_floor": free_floor,
            "healthy": healthy,
        }
        records.append(rec)
        if not free_floor:
            return records, {"step": step, "reason": "floor_contact", "min_floor_dist_lo": min_dist}
    return records, None


ELIXIR_EVAL_SCRIPT = r"""
{:ok, src} = Muro.emit_file(System.argv() |> Enum.at(0), RlHopperHarness)
[{mod, _}] = Code.compile_string(src)
scale = 1_099_511_627_776
to_sint = fn x ->
  k = round(x * scale)
  if k < 0, do: {:sInt, true, -k}, else: {:sInt, false, k}
end
sint_to_int = fn
  {:sInt, false, m} -> m
  {:sInt, true, m} -> -m
end
sint_to_float = fn s -> sint_to_int.(s) / scale end
to_vec6 = fn xs -> List.to_tuple([:vec6 | Enum.map(xs, to_sint)]) end
to_vec3 = fn xs -> List.to_tuple([:vec3 | Enum.map(xs, to_sint)]) end
to_torque = fn
  -1 -> :tNeg
  0 -> :tZero
  1 -> :tPos
end
to_act = fn xs -> List.to_tuple([:mkAct | Enum.map(xs, to_torque)]) end
v6_ints = fn v -> v |> Tuple.to_list() |> tl() |> Enum.map(sint_to_int) end
v6_flts = fn v -> v |> Tuple.to_list() |> tl() |> Enum.map(sint_to_float) end
max_diff = fn a, b -> Enum.zip(a, b) |> Enum.map(fn {x, y} -> abs(x - y) end) |> Enum.max() end
wbool_to_bool = fn
  true -> true
  false -> false
end

ref = System.argv() |> Enum.at(1) |> File.read!() |> :json.decode()

eval_suite = fn name, eps, mode ->
  if eps == [] do
    {0, 0, 0, 0, 0}
  else
  t0 = System.monotonic_time(:millisecond)
  acc =
    Enum.reduce(eps, %{s1q: [], s1v: [], s1r: [], h: %{}, uq: 0, uv: 0, ur: 0, hm: 0, u_steps: 0}, fn ep, acc ->
      s0 = {:hopperState, to_vec6.(ep["init_qpos"]), to_vec6.(ep["init_qvel"]), 0}
      {_, acc2} =
        ep["steps"]
        |> Enum.with_index(1)
        |> Enum.reduce({s0, acc}, fn {st, idx}, {sr, a} ->
          sx = {:hopperState, to_vec6.(st["q_before"]), to_vec6.(st["v_before"]), idx - 1}
          {:hopperStepOut, {:hopperState, q1, v1, _}, r1, h1} =
            if mode == :cont, do: mod.stepCont(sx, to_vec3.(st["act"])), else: mod.stepDiscrete(sx, to_act.(st["act_int"]))
          dq1 = max_diff.(v6_flts.(q1), st["q_after"])
          dv1 = max_diff.(v6_flts.(v1), st["v_after"])
          dr1 = abs(sint_to_float.(r1) - st["reward"])
          uq1 = max_diff.(v6_ints.(q1), st["py_q40_q"])
          uv1 = max_diff.(v6_ints.(v1), st["py_q40_v"])
          ur1 = abs(sint_to_int.(r1) - st["py_q40_r"])
          hm1 = if wbool_to_bool.(h1) == st["healthy"] and wbool_to_bool.(h1) == st["py_q40_h"], do: 0, else: 1

          {:hopperStepOut, sr2, rr, hr} =
            if mode == :cont, do: mod.stepCont(sr, to_vec3.(st["act"])), else: mod.stepDiscrete(sr, to_act.(st["act_int"]))
          {:hopperState, qr, vr, _} = sr2
          uqr = max_diff.(v6_ints.(qr), st["py_q40_roll_q"])
          uvr = max_diff.(v6_ints.(vr), st["py_q40_roll_v"])
          urr = abs(sint_to_int.(rr) - st["py_q40_roll_r"])
          hmr = if wbool_to_bool.(hr) == st["py_q40_roll_h"], do: 0, else: 1

          h =
            if idx in [5, 10, 20, 50, 100] do
              Map.update(a.h, idx, [{max_diff.(v6_flts.(qr), st["q_after"]), max_diff.(v6_flts.(vr), st["v_after"]), abs(sint_to_float.(rr) - st["reward"])}],
                &[{max_diff.(v6_flts.(qr), st["q_after"]), max_diff.(v6_flts.(vr), st["v_after"]), abs(sint_to_float.(rr) - st["reward"])} | &1])
            else
              a.h
            end
          {sr2, %{a |
            s1q: [dq1 | a.s1q], s1v: [dv1 | a.s1v], s1r: [dr1 | a.s1r], h: h,
            uq: max(a.uq, max(uq1, uqr)),
            uv: max(a.uv, max(uv1, uvr)),
            ur: max(a.ur, max(ur1, urr)),
            hm: a.hm + hm1 + hmr,
            u_steps: a.u_steps + 2
          }}
        end)
      acc2
    end)
  dt = System.monotonic_time(:millisecond) - t0
  mean = fn xs -> Enum.sum(xs) / length(xs) end
  fmt = fn x -> :io_lib.format("~.3e", [x]) |> IO.iodata_to_binary() end
  IO.puts("\n=== #{name} (#{length(eps)} rollouts, #{length(acc.s1q)} env steps, #{dt} ms) ===")
  IO.puts("  Python Q40 cross-check (#{acc.u_steps} env steps): max ULP q=#{acc.uq}, v=#{acc.uv}, r=#{acc.ur}, health_mismatches=#{acc.hm}")
  IO.puts("  1-step (N=#{length(acc.s1q)}): max|dq|=#{fmt.(Enum.max(acc.s1q))} mean|dq|=#{fmt.(mean.(acc.s1q))} | max|dv|=#{fmt.(Enum.max(acc.s1v))} mean|dv|=#{fmt.(mean.(acc.s1v))} | max|dr|=#{fmt.(Enum.max(acc.s1r))} mean|dr|=#{fmt.(mean.(acc.s1r))}")
  for k <- [5, 10, 20, 50, 100], Map.has_key?(acc.h, k) do
    vs = Map.fetch!(acc.h, k)
    qs = Enum.map(vs, &elem(&1, 0)); vvs = Enum.map(vs, &elem(&1, 1)); rs = Enum.map(vs, &elem(&1, 2))
    IO.puts("  #{String.pad_leading(Integer.to_string(k), 3)}-step (N=#{length(vs)}): max|dq|=#{fmt.(Enum.max(qs))} mean|dq|=#{fmt.(mean.(qs))} | max|dv|=#{fmt.(Enum.max(vvs))} mean|dv|=#{fmt.(mean.(vvs))} | max|dr|=#{fmt.(Enum.max(rs))} mean|dr|=#{fmt.(mean.(rs))}")
  end
  {acc.uq, acc.uv, acc.ur, acc.hm, acc.u_steps}
  end
end

r1 = eval_suite.("Continuous random [-1,1]^3, terminate=False (stepCont)", ref["continuous_random"], :cont)
r2 = eval_suite.("Discrete random {-1,0,+1}^3, terminate=False (stepDiscrete)", ref["discrete_random"], :disc)
r3 = eval_suite.("Healthy-terminated random [-1,1]^3, terminate=True (stepCont)", ref["healthy_terminated"], :cont)

all_uq = Enum.max([elem(r1, 0), elem(r2, 0), elem(r3, 0)])
all_uv = Enum.max([elem(r1, 1), elem(r2, 1), elem(r3, 1)])
all_ur = Enum.max([elem(r1, 2), elem(r2, 2), elem(r3, 2)])
all_hm = elem(r1, 3) + elem(r2, 3) + elem(r3, 3)
all_n = elem(r1, 4) + elem(r2, 4) + elem(r3, 4)
IO.puts("\nOverall Muro-emitted Elixir vs Python Q40 (#{all_n} total env steps across all 3 suites): max ULP q=#{all_uq}, v=#{all_uv}, r=#{all_ur}, health_mismatches=#{all_hm}")
if all_uq != 0 or all_uv != 0 or all_ur != 0 or all_hm != 0 do
  raise "Mismatch between Muro-emitted Elixir and Python Q40"
end
"""


def round_half_away(x):
    """Exact IEEE-754 round-half-away-from-zero matching Elixir/Erlang round/1."""
    if x >= 0.0:
        f = math.floor(x)
        return int(f + 1) if (x - f) >= 0.5 else int(f)
    c = math.ceil(x)
    return int(c - 1) if (c - x) >= 0.5 else int(c)


def run_lyapunov_baseline(rollouts=10, steps=100, eps=1e-15):
    """Measure MuJoCo 4.2.0 intrinsic sensitivity to a uniform +eps initial qpos perturbation."""
    for term_flag in (False, True):
        env_a = gym.make("Hopper-v5", terminate_when_unhealthy=term_flag)
        env_b = gym.make("Hopper-v5", terminate_when_unhealthy=term_flag)
        da, db = env_a.unwrapped.data, env_b.unwrapped.data
        rng = np.random.default_rng(123)
        horizons = [h for h in (5, 10, 20, 50, 100) if h <= steps]
        per_h = {h: [] for h in horizons}
        t0 = time.time()
        for ep in range(rollouts):
            env_a.reset(seed=ep)
            env_b.reset(seed=ep)
            env_b.unwrapped.set_state(da.qpos.copy() + eps, da.qvel.copy())
            for t in range(1, steps + 1):
                act = rng.uniform(-1.0, 1.0, size=3)
                _, _, ta, _, _ = env_a.step(act)
                _, _, tb, _, _ = env_b.step(act)
                if t in per_h:
                    per_h[t].append(float(np.max(np.abs(da.qpos - db.qpos))))
                if term_flag and (ta or tb):
                    break
        dt = time.time() - t0
        print(
            f"MuJoCo {mujoco.__version__} +{eps:.0e} initial qpos perturbation "
            f"(terminate={term_flag}, {rollouts} rollouts x {steps} steps, {dt:.2f}s):",
            flush=True,
        )
        for h in horizons:
            vals = per_h[h]
            if vals:
                print(f"  {h:3d}-step (N={len(vals):2d}): max|dq|={max(vals):.3e} mean|dq|={np.mean(vals):.3e}", flush=True)
        env_a.close()
        env_b.close()


def run_precision_sweep(f64_rollouts=10, f64_steps=100, q_rollouts=5, q_steps=100):
    env = gym.make("Hopper-v5", terminate_when_unhealthy=False)
    u = env.unwrapped
    m, d = u.model, u.data
    hf64 = HopperFloat64(m)

    t0 = time.time()
    rng = np.random.default_rng(123)
    e1q, e1v, e1r, e20q, e100q = [], [], [], [], []
    for ep in range(f64_rollouts):
        env.reset(seed=ep)
        qm, vm = d.qpos.copy(), d.qvel.copy()
        for t in range(f64_steps):
            act = rng.uniform(-1.0, 1.0, size=3)
            qs, vs, rs, _ = hf64.step(d.qpos.copy(), d.qvel.copy(), act)
            _, r_ref, _, _, _ = env.step(act)
            e1q.append(float(np.max(np.abs(qs - d.qpos))))
            e1v.append(float(np.max(np.abs(vs - d.qvel))))
            e1r.append(abs(rs - r_ref))
            qm, vm, _, _ = hf64.step(qm, vm, act)
            dq = float(np.max(np.abs(qm - d.qpos)))
            if t == 19: e20q.append(dq)
            if t == f64_steps - 1: e100q.append(dq)
    print(
        f"f64  ({f64_rollouts}x{f64_steps}, {time.time()-t0:.1f}s) | "
        f"1-step max|dq|={max(e1q):.3e} mean={np.mean(e1q):.3e} max|dv|={max(e1v):.3e} max|dr|={max(e1r):.3e} | "
        f"20-step max|dq|={max(e20q):.3e} | {f64_steps}-step max|dq|={max(e100q):.3e}",
        flush=True,
    )

    for qbits in (16, 20, 24, 28, 32, 36, 40):
        t0 = time.time()
        fx = HopperFixed(m, qbits)
        S = fx.S
        rng = np.random.default_rng(123)
        e1q, e1v, e1r, e20q, e50q, e100q = [], [], [], [], [], []
        for ep in range(q_rollouts):
            env.reset(seed=ep)
            qm = [round_half_away(float(x) * S) for x in d.qpos]
            vm = [round_half_away(float(x) * S) for x in d.qvel]
            for t in range(q_steps):
                act = rng.uniform(-1.0, 1.0, size=3)
                aq = [round_half_away(float(x) * S) for x in act]
                qs, vs, rs, _ = fx.step(
                    [round_half_away(float(x) * S) for x in d.qpos],
                    [round_half_away(float(x) * S) for x in d.qvel],
                    aq,
                )
                _, r_ref, _, _, _ = env.step(act)
                e1q.append(max(abs(qs[i] / S - d.qpos[i]) for i in range(6)))
                e1v.append(max(abs(vs[i] / S - d.qvel[i]) for i in range(6)))
                e1r.append(abs(rs / S - r_ref))
                qm, vm, _, _ = fx.step(qm, vm, aq)
                dq = max(abs(qm[i] / S - d.qpos[i]) for i in range(6))
                if t == 19: e20q.append(dq)
                if t == 49: e50q.append(dq)
                if t == q_steps - 1: e100q.append(dq)
        extra = f" | max_u64_bits={fx.max_u64.bit_length()}" if qbits == 40 else ""
        print(
            f"Q{qbits:2d}  ({q_rollouts}x{q_steps}, {time.time()-t0:.1f}s) | "
            f"1-step max|dq|={max(e1q):.3e} mean={np.mean(e1q):.3e} max|dv|={max(e1v):.3e} max|dr|={max(e1r):.3e} | "
            f"20-step={max(e20q):.3e} | 50-step={max(e50q):.3e} | {q_steps}-step={max(e100q):.3e}{extra}",
            flush=True,
        )
    env.close()


def run_phase2_diagnostics():
    """Run Phase 2 box-CEGAR feasibility diagnostics on the unsimplified 11D Hopper dynamics."""
    env = gym.make("Hopper-v5", terminate_when_unhealthy=False)
    env_fd = gym.make("Hopper-v5", terminate_when_unhealthy=False)
    env.reset(seed=0)
    env_fd.reset(seed=0)
    m, d = env.unwrapped.model, env.unwrapped.data
    d_fd = env_fd.unwrapped.data
    hf64 = HopperFloat64(m)

    q_init = np.array([0.0, 1.25, 0.0, 0.0, 0.0, 0.0])
    v_init = np.zeros(6)
    ctrl0 = np.array([0.0, 0.0, 0.0])

    print("1. Free-space interval arithmetic through 6x6 LDL^T + 4 RK4 substeps (zero contacts, zero limits, zero QP):", flush=True)
    for rad in (0.05, 0.01, 0.005, 1e-3, 1e-6):
        res = free_space_interval_step(hf64, q_init, v_init, ctrl0, rad)
        if not res["ok"]:
            print(
                f"  init rad={rad:g}: substep {res['substep']} stage {res['stage']} pivot crosses zero: "
                f"D[{res['pivot_idx']}] in [{res['pivot_lo']:.3f}, {res['pivot_hi']:.3f}]",
                flush=True,
            )
        else:
            print(
                f"  init rad={rad:g}: 1 env step (4 RK4 substeps) max_qw={res['max_qw']:.3e}, "
                f"max_vw={res['max_vw']:.4e} ({res['v_growth']:.2e}x velocity width growth from {2.0*rad:.0e})",
                flush=True,
            )

    print("2. Translation-invariant midpoint-preconditioned Rump solves (R = M(q_c)^(-1)):", flush=True)
    for rad in (0.05, 0.01, 0.005, 0.001, 1e-4):
        q_iv = [Interval(q_init[i] - rad, q_init[i] + rad) for i in range(6)]
        q_iv[0] = Interval(0.0)
        v_iv = [Interval(v_init[i] - rad, v_init[i] + rad) for i in range(6)]
        a_iv, rho = rump_solve_acc(hf64, q_iv, v_iv, ctrl0)
        status = "contractive" if a_iv is not None else "non-contractive (rho >= 1)"
        print(f"  init rad={rad:g}: rho={rho:.4f} ({status})", flush=True)

    rump_recs, rump_stop = rump_free_flight_rollout(hf64, q_init, v_init, ctrl0, rad=1e-4, max_steps=14)
    free_healthy_steps = sum(1 for r in rump_recs if r["free_floor"] and r["healthy"])
    last_free = next((r for r in reversed(rump_recs) if r["free_floor"]), None)
    print(
        f"  free-flight box survival at rad=1e-4: {free_healthy_steps} healthy floor-free steps "
        f"(step {last_free['step']} z=[{last_free['z_lo']:.4f}, {last_free['z_hi']:.4f}], "
        f"min_floor_dist_lo={last_free['min_floor_dist_lo']:.5f} >= {hf64.margin_con}); "
        f"stops at step {rump_stop['step']} ({rump_stop['reason']}, "
        f"min_floor_dist_lo={rump_stop.get('min_floor_dist_lo', 0.0):.5f} < {hf64.margin_con}, "
        f"with q3/q4=0 joint stops also active)",
        flush=True,
    )

    def step_11(s11, act):
        env_fd.unwrapped.set_state(np.concatenate([[0.0], s11[:5]]), s11[5:])
        env_fd.step(act)
        return np.concatenate([d_fd.qpos[1:], d_fd.qvel])

    def jac_11(s11, act, eps=1e-6):
        J = np.zeros((11, 11))
        for k in range(11):
            sp = s11.copy(); sp[k] += eps
            sm = s11.copy(); sm[k] -= eps
            J[:, k] = (step_11(sp, act) - step_11(sm, act)) / (2.0 * eps)
        return J

    print("3. Exact 11x11 single-step Jacobian norms around drop contact and synthesized hopping:", flush=True)
    env.unwrapped.set_state(q_init, v_init)
    infs, twos = [], []
    for t in range(30):
        s = np.concatenate([d.qpos[1:], d.qvel])
        J = jac_11(s, ctrl0)
        infs.append(float(np.linalg.norm(J, np.inf)))
        twos.append(float(np.linalg.norm(J, 2)))
        env.step(ctrl0)
    print(
        f"  zero-ctrl drop (t=0..29): ||J_1||_inf min={min(infs):.2f} mean={np.mean(infs):.2f} max={max(infs):.2f} | "
        f"||J_1||_2 min={min(twos):.2f} mean={np.mean(twos):.2f} max={max(twos):.2f}",
        flush=True,
    )

    env.reset(seed=0)
    hop_infs, hop_twos = [], []
    for t in range(1000):
        s = np.concatenate([d.qpos[1:], d.qvel])
        act = eval_synth_policy_q40(d.qpos, d.qvel)
        J = jac_11(s, act)
        hop_infs.append(float(np.linalg.norm(J, np.inf)))
        hop_twos.append(float(np.linalg.norm(J, 2)))
        env.step(act)
    print(
        f"  synthesized hopping (seed 0, t=0..999): ||J_1||_inf min={min(hop_infs):.2f} "
        f"mean={np.mean(hop_infs):.2f} max={max(hop_infs):.2f} | "
        f"||J_1||_2 min={min(hop_twos):.2f} mean={np.mean(hop_twos):.2f} max={max(hop_twos):.2f}",
        flush=True,
    )
    env.close()
    env_fd.close()


def eval_synth_policy_q40(qpos, qvel):
    """Exact Q40 evaluation of the Muro-synthesized PolicyProg in examples/rl_hopper_synth_policy.muro.

    Reads raw unclipped qvel matching `obsAt` in `examples/rl_hopper_numeric.muro`
    (Gymnasium `HopperEnv._get_obs()` clips qvel to [-10, 10]; physics and `is_healthy`
    use unclipped qvel).
    """
    S = 1 << 40
    INIT_Z_U = 1374389534720
    FOOT_THR = -73322994987

    def mul_q40(a, b):
        neg = (a < 0) != (b < 0)
        m = (abs(a) * abs(b)) >> 40
        return -m if neg else m

    q = [round_half_away(float(x) * S) for x in qpos]
    v = [round_half_away(float(x) * S) for x in qvel]
    obs = [q[1] - INIT_Z_U, q[2], q[3], q[4], q[5], v[0], v[1], v[2], v[3], v[4], v[5]]
    s_th = mul_q40(1099511627776, obs[0]) + mul_q40(-274877906944, obs[4]) + mul_q40(-549755813888, obs[8])
    a_th = 0.0 if s_th < 0 else 1.0
    s_lg = mul_q40(1099511627776, obs[1]) + mul_q40(1099511627776, obs[7])
    a_lg = 1.0 if s_lg < 0 else -1.0
    s_ft = mul_q40(893353197568, obs[0]) + mul_q40(137438953472, obs[3])
    a_ft = -1.0 if s_ft < FOOT_THR else 1.0
    return np.array([a_th, a_lg, a_ft], dtype=np.float64)


def run_policy_outside_check(seeds=20, steps=1000):
    """Outside transfer check of the Muro-synthesized policy in real MuJoCo Hopper-v5 (post-synthesis only)."""
    env = gym.make("Hopper-v5", terminate_when_unhealthy=True)
    d = env.unwrapped.data
    rets, lens, dxs, vxs = [], [], [], []
    for seed in range(seeds):
        env.reset(seed=seed)
        x0 = float(d.qpos[0])
        ep_ret = 0.0
        ep_len = 0
        for _ in range(steps):
            act = eval_synth_policy_q40(d.qpos, d.qvel)
            _, r, term, trunc, _ = env.step(act)
            ep_ret += float(r)
            if not term:
                ep_len += 1
            if term or trunc:
                break
        dx = float(d.qpos[0]) - x0
        rets.append(ep_ret)
        lens.append(ep_len)
        dxs.append(dx)
        vxs.append(dx / (max(ep_len, 1) * 0.008))
    env.close()

    print(
        f"Real MuJoCo {mujoco.__version__} / Gymnasium {gym.__version__} outside check "
        f"({seeds} seeds x {steps} steps):",
        flush=True,
    )
    print(
        f"  Return:        mean={np.mean(rets):.2f}, std={np.std(rets):.2f}, "
        f"min={np.min(rets):.2f}, max={np.max(rets):.2f}",
        flush=True,
    )
    print(
        f"  Healthy steps: mean={np.mean(lens):.2f}/{steps} "
        f"(fraction={np.mean(lens)/steps:.4f}), min={np.min(lens)}, max={np.max(lens)}, "
        f"full={sum(l == steps for l in lens)}/{seeds}",
        flush=True,
    )
    print(
        f"  Forward dx:    mean={np.mean(dxs):.3f} m, min={np.min(dxs):.3f} m, max={np.max(dxs):.3f} m",
        flush=True,
    )
    print(
        f"  Forward vx:    mean={np.mean(vxs):.3f} m/s, min={np.min(vxs):.3f} m/s, max={np.max(vxs):.3f} m/s",
        flush=True,
    )


def run_muro_elixir_fidelity(repo_root, cont_rollouts=20, disc_rollouts=10, healthy_rollouts=20, steps=100):
    env_nt = gym.make("Hopper-v5", terminate_when_unhealthy=False)
    env_t = gym.make("Hopper-v5", terminate_when_unhealthy=True)
    m = env_nt.unwrapped.model
    d_nt = env_nt.unwrapped.data
    d_t = env_t.unwrapped.data
    fx40 = HopperFixed(m, 40)
    S = 1 << 40
    to_q40 = lambda xs: [round_half_away(float(x) * S) for x in xs]

    ref = {"continuous_random": [], "discrete_random": [], "healthy_terminated": []}
    rng = np.random.default_rng(2026)

    t0 = time.time()
    n_floor = n_lim = n_self = 0
    for ep in range(cont_rollouts):
        env_nt.reset(seed=ep)
        init_q = d_nt.qpos.tolist(); init_v = d_nt.qvel.tolist()
        rq, rv = to_q40(init_q), to_q40(init_v)
        rec = {"seed": ep, "init_qpos": init_q, "init_qvel": init_v, "steps": []}
        for t in range(steps):
            qb, vb = d_nt.qpos.tolist(), d_nt.qvel.tolist()
            act = rng.uniform(-1.0, 1.0, size=3)
            act_l = act.tolist(); act_q = to_q40(act_l)
            _, r, _, _, _ = env_nt.step(act)
            h_ref = bool(env_nt.unwrapped.is_healthy)
            if any(d_nt.contact[i].geom1 == 0 for i in range(d_nt.ncon)): n_floor += 1
            if any(d_nt.contact[i].geom1 > 0 for i in range(d_nt.ncon)): n_self += 1
            if any(d_nt.efc_type[i] == 3 for i in range(d_nt.nefc)): n_lim += 1
            qq, vv, rr, hh = fx40.step(to_q40(qb), to_q40(vb), act_q)
            rq, rv, r_roll, h_roll = fx40.step(rq, rv, act_q)
            rec["steps"].append({
                "q_before": qb, "v_before": vb, "act": act_l,
                "q_after": d_nt.qpos.tolist(), "v_after": d_nt.qvel.tolist(),
                "reward": float(r), "healthy": h_ref,
                "py_q40_q": qq, "py_q40_v": vv, "py_q40_r": rr, "py_q40_h": hh,
                "py_q40_roll_q": rq, "py_q40_roll_v": rv, "py_q40_roll_r": r_roll, "py_q40_roll_h": h_roll,
            })
        ref["continuous_random"].append(rec)

    for ep in range(disc_rollouts):
        env_nt.reset(seed=100 + ep)
        init_q = d_nt.qpos.tolist(); init_v = d_nt.qvel.tolist()
        rq, rv = to_q40(init_q), to_q40(init_v)
        rec = {"seed": 100 + ep, "init_qpos": init_q, "init_qvel": init_v, "steps": []}
        for t in range(steps):
            qb, vb = d_nt.qpos.tolist(), d_nt.qvel.tolist()
            act_i = rng.integers(-1, 2, size=3)
            act_il = act_i.tolist(); act_q = [a * S for a in act_il]
            _, r, _, _, _ = env_nt.step(act_i.astype(np.float64))
            h_ref = bool(env_nt.unwrapped.is_healthy)
            qq, vv, rr, hh = fx40.step(to_q40(qb), to_q40(vb), act_q)
            rq, rv, r_roll, h_roll = fx40.step(rq, rv, act_q)
            rec["steps"].append({
                "q_before": qb, "v_before": vb, "act_int": act_il,
                "q_after": d_nt.qpos.tolist(), "v_after": d_nt.qvel.tolist(),
                "reward": float(r), "healthy": h_ref,
                "py_q40_q": qq, "py_q40_v": vv, "py_q40_r": rr, "py_q40_h": hh,
                "py_q40_roll_q": rq, "py_q40_roll_v": rv, "py_q40_roll_r": r_roll, "py_q40_roll_h": h_roll,
            })
        ref["discrete_random"].append(rec)

    for ep in range(healthy_rollouts):
        env_t.reset(seed=200 + ep)
        init_q = d_t.qpos.tolist(); init_v = d_t.qvel.tolist()
        rq, rv = to_q40(init_q), to_q40(init_v)
        rec = {"seed": 200 + ep, "init_qpos": init_q, "init_qvel": init_v, "steps": []}
        for t in range(steps):
            qb, vb = d_t.qpos.tolist(), d_t.qvel.tolist()
            act = rng.uniform(-1.0, 1.0, size=3)
            act_l = act.tolist(); act_q = to_q40(act_l)
            _, r, term, _, _ = env_t.step(act)
            h_ref = bool(env_t.unwrapped.is_healthy)
            qq, vv, rr, hh = fx40.step(to_q40(qb), to_q40(vb), act_q)
            rq, rv, r_roll, h_roll = fx40.step(rq, rv, act_q)
            rec["steps"].append({
                "q_before": qb, "v_before": vb, "act": act_l,
                "q_after": d_t.qpos.tolist(), "v_after": d_t.qvel.tolist(),
                "reward": float(r), "healthy": h_ref,
                "py_q40_q": qq, "py_q40_v": vv, "py_q40_r": rr, "py_q40_h": hh,
                "py_q40_roll_q": rq, "py_q40_roll_v": rv, "py_q40_roll_r": r_roll, "py_q40_roll_h": h_roll,
            })
            if term:
                break
        ref["healthy_terminated"].append(rec)

    env_nt.close()
    env_t.close()

    total_steps = sum(len(ep["steps"]) for suite in ref.values() for ep in suite)
    print(
        f"Prepared MuJoCo + Python Q40 reference ({total_steps} 1-step + {total_steps} rollout steps; "
        f"cont floor={n_floor}, lim={n_lim}, self={n_self}; max_u64_bits={fx40.max_u64.bit_length()}) "
        f"in {time.time()-t0:.1f}s",
        flush=True,
    )

    with tempfile.TemporaryDirectory() as td:
        ref_path = os.path.join(td, "ref.json")
        exs_path = os.path.join(td, "eval.exs")
        with open(ref_path, "w") as f:
            json.dump(ref, f)
        with open(exs_path, "w") as f:
            f.write(ELIXIR_EVAL_SCRIPT)
        book_path = os.path.join(repo_root, "examples", "rl_hopper.muro")
        subprocess.run(["mix", "run", exs_path, book_path, ref_path], cwd=repo_root, check=True)


RUST_CHECK_DRIVER = r"""
#[allow(warnings)]
mod rl_hopper;
use rl_hopper::*;
use std::io::{self, BufRead};
use std::time::Instant;

fn to_sint(k: i64) -> SInt {
    if k < 0 { sInt(true, k.unsigned_abs()) } else { sInt(false, k as u64) }
}

fn from_sint(s: SInt) -> i64 {
    match s {
        SInt::sInt(true, m) => -(m as i64),
        SInt::sInt(false, m) => m as i64,
    }
}

fn to_torque(t: i8) -> JointTorque {
    match t {
        -1 => tNeg(),
        0 => tZZero(),
        _ => tPos(),
    }
}

fn main() {
    let stdin = io::stdin();
    let mut lines: Vec<String> = stdin.lock().lines().map(|l| l.unwrap()).collect();
    let mut cases: Vec<(bool, [i64; 12], [i64; 3])> = Vec::with_capacity(lines.len());
    for line in lines.drain(..) {
        let toks: Vec<&str> = line.split_whitespace().collect();
        if toks.is_empty() { continue; }
        let is_disc = toks[0] == "D";
        let mut st = [0i64; 12];
        for i in 0..12 { st[i] = toks[1 + i].parse().unwrap(); }
        let mut act = [0i64; 3];
        for i in 0..3 { act[i] = toks[13 + i].parse().unwrap(); }
        cases.push((is_disc, st, act));
    }

    let t0 = Instant::now();
    let mut outputs: Vec<String> = Vec::with_capacity(cases.len());
    for &(is_disc, st_arr, act_arr) in &cases {
        let st = hopperState(
            vec6(to_sint(st_arr[0]), to_sint(st_arr[1]), to_sint(st_arr[2]),
                 to_sint(st_arr[3]), to_sint(st_arr[4]), to_sint(st_arr[5])),
            vec6(to_sint(st_arr[6]), to_sint(st_arr[7]), to_sint(st_arr[8]),
                 to_sint(st_arr[9]), to_sint(st_arr[10]), to_sint(st_arr[11])),
            0u64,
        );
        let out = if is_disc {
            let a = mkAct(to_torque(act_arr[0] as i8), to_torque(act_arr[1] as i8), to_torque(act_arr[2] as i8));
            stepDiscrete(st, a)
        } else {
            let a = vec3(to_sint(act_arr[0]), to_sint(act_arr[1]), to_sint(act_arr[2]));
            stepCont(st, a)
        };
        let Vec6::vec6(q0, q1, q2, q3, q4, q5) = hopperQpos(stepOutState(out));
        let Vec6::vec6(v0, v1, v2, v3, v4, v5) = hopperQvel(stepOutState(out));
        let r = from_sint(stepOutReward(out));
        let h = if stepOutHealthy(out) { 1 } else { 0 };
        outputs.push(format!(
            "{} {} {} {} {} {} {} {} {} {} {} {} {} {}",
            from_sint(q0), from_sint(q1), from_sint(q2), from_sint(q3), from_sint(q4), from_sint(q5),
            from_sint(v0), from_sint(v1), from_sint(v2), from_sint(v3), from_sint(v4), from_sint(v5),
            r, h
        ));
    }
    let elapsed_us = t0.elapsed().as_micros().max(1);
    for line in outputs {
        println!("{}", line);
    }
    println!("ELAPSED_US {}", elapsed_us);
}
"""


def run_muro_rust_check(repo_root, cont_steps=100, disc_steps=100):
    """Emit examples/rl_hopper.muro to Rust (-O) and verify 0-ULP agreement over 200 steps."""
    env = gym.make("Hopper-v5", terminate_when_unhealthy=False)
    m, d = env.unwrapped.model, env.unwrapped.data
    fx40 = HopperFixed(m, 40)
    S = 1 << 40
    to_q40 = lambda xs: [round_half_away(float(x) * S) for x in xs]
    rng = np.random.default_rng(2026)

    cases_in = []
    expected = []

    env.reset(seed=0)
    for _ in range(cont_steps):
        qb, vb = to_q40(d.qpos), to_q40(d.qvel)
        act = rng.uniform(-1.0, 1.0, size=3)
        act_q = to_q40(act.tolist())
        env.step(act)
        qq, vv, rr, hh = fx40.step(qb, vb, act_q)
        cases_in.append("C " + " ".join(str(x) for x in qb + vb + act_q))
        expected.append((qq, vv, rr, hh))

    env.reset(seed=1)
    for _ in range(disc_steps):
        qb, vb = to_q40(d.qpos), to_q40(d.qvel)
        act_i = rng.integers(-1, 2, size=3)
        act_q = [int(a) * S for a in act_i]
        env.step(act_i.astype(np.float64))
        qq, vv, rr, hh = fx40.step(qb, vb, act_q)
        cases_in.append("D " + " ".join(str(x) for x in qb + vb + [int(a) for a in act_i]))
        expected.append((qq, vv, rr, hh))
    env.close()

    with tempfile.TemporaryDirectory() as td:
        rs_path = os.path.join(td, "rl_hopper.rs")
        driver_path = os.path.join(td, "driver.rs")
        bin_path = os.path.join(td, "rust_check")
        book_path = os.path.join(repo_root, "examples", "rl_hopper.muro")
        emit_cmd = (
            '{:ok, book} = Muro.Load.file(System.argv() |> Enum.at(0), []); '
            'erased = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book(); '
            '{:ok, rs} = Muro.Emit.Rust.render(erased, "rl_hopper", []); '
            'File.write!(System.argv() |> Enum.at(1), rs)'
        )
        subprocess.run(
            ["mix", "run", "-e", emit_cmd, "--", book_path, rs_path],
            cwd=repo_root,
            check=True,
        )
        with open(driver_path, "w") as f:
            f.write(RUST_CHECK_DRIVER)
        subprocess.run(
            ["rustc", "--edition=2021", "-O", driver_path, "-o", bin_path],
            check=True,
        )
        proc = subprocess.run(
            [bin_path],
            input="\n".join(cases_in) + "\n",
            text=True,
            capture_output=True,
            check=True,
        )

    out_lines = [l for l in proc.stdout.strip().splitlines() if l]
    elapsed_us = int(out_lines[-1].split()[1])
    res_lines = out_lines[:-1]
    assert len(res_lines) == len(expected), f"expected {len(expected)} outputs, got {len(res_lines)}"

    max_uq = max_uv = max_ur = hm = 0
    for line, (eq, ev, er, eh) in zip(res_lines, expected):
        nums = [int(x) for x in line.split()]
        rq, rv, rr, rh = nums[0:6], nums[6:12], nums[12], (nums[13] == 1)
        max_uq = max(max_uq, max(abs(rq[i] - eq[i]) for i in range(6)))
        max_uv = max(max_uv, max(abs(rv[i] - ev[i]) for i in range(6)))
        max_ur = max(max_ur, abs(rr - er))
        if rh != eh:
            hm += 1

    total = len(expected)
    sps = total * 1_000_000.0 / elapsed_us
    print(
        f"Muro-emitted Rust (rustc --edition=2021 -O) vs Python Q40 ({cont_steps} cont + {disc_steps} disc = {total} steps): "
        f"max ULP q={max_uq}, v={max_uv}, r={max_ur}, health_mismatches={hm} | "
        f"single-thread throughput={sps:.1f} steps/sec ({elapsed_us/1000.0:.2f} ms)",
        flush=True,
    )
    if max_uq != 0 or max_uv != 0 or max_ur != 0 or hm != 0:
        raise RuntimeError("Mismatch between Muro-emitted Rust and Python Q40")


def main():
    parser = argparse.ArgumentParser(description="Hopper-v5 MuJoCo vs Muro fidelity harness")
    parser.add_argument("--lyapunov", action="store_true", help="Run MuJoCo 1e-15 Lyapunov baseline (always on by default)")
    parser.add_argument("--sweep", action="store_true", help="Run float64 (10x100) and Q16..Q40 (5x100) precision sweep")
    parser.add_argument("--phase2-diagnostics", action="store_true", help="Run Phase 2 interval-arithmetic, Rump, and 11x11 Jacobian diagnostics")
    parser.add_argument("--eval-policy", action="store_true", help="Run 20-seed x 1000-step outside MuJoCo transfer check on the Muro-synthesized policy")
    parser.add_argument("--rust-check", action="store_true", help="Run Muro-emitted Rust (-O) 0-ULP check over 200 continuous/discrete steps")
    parser.add_argument("--rollouts", type=int, default=20, help="Continuous random rollouts for Elixir comparison")
    parser.add_argument("--disc-rollouts", type=int, default=10, help="Discrete random rollouts for Elixir comparison")
    parser.add_argument("--healthy-rollouts", type=int, default=20, help="Healthy-terminated rollouts for Elixir comparison")
    parser.add_argument("--steps", type=int, default=100, help="Max steps per rollout for Elixir comparison")
    parser.add_argument("--skip-elixir", action="store_true", help="Skip Muro-emitted Elixir evaluation")
    args = parser.parse_args()

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    print(f"Reference versions: MuJoCo {mujoco.__version__}, Gymnasium {gym.__version__}", flush=True)

    with tempfile.TemporaryDirectory() as workdir:
        os.chdir(workdir)
        print("\n=== MuJoCo 4.2.0 Lyapunov sensitivity baseline (10 rollouts x 100 steps) ===", flush=True)
        run_lyapunov_baseline(rollouts=10, steps=100, eps=1e-15)
        if args.sweep:
            print("\n=== Precision sweep (float64 10x100, Q16..Q40 5x100) ===", flush=True)
            run_precision_sweep(f64_rollouts=10, f64_steps=100, q_rollouts=5, q_steps=100)
        if args.phase2_diagnostics:
            print("\n=== Phase 2 formal-verification diagnostics ===", flush=True)
            run_phase2_diagnostics()
        if args.eval_policy:
            print("\n=== Muro-synthesized Hopper policy outside check (real MuJoCo) ===", flush=True)
            run_policy_outside_check(seeds=20, steps=1000)
        if args.rust_check:
            print("\n=== Emitted Muro Rust (-O) 0-ULP and throughput check ===", flush=True)
            run_muro_rust_check(repo_root, cont_steps=100, disc_steps=100)
        if not args.skip_elixir:
            print("\n=== Emitted Muro Elixir vs real MuJoCo Hopper-v5 ===", flush=True)
            run_muro_elixir_fidelity(
                repo_root,
                cont_rollouts=args.rollouts,
                disc_rollouts=args.disc_rollouts,
                healthy_rollouts=args.healthy_rollouts,
                steps=args.steps,
            )


if __name__ == "__main__":
    main()
