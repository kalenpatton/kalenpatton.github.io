#!/usr/bin/env python3
"""Recompute the numbers of Appendix D ("Below 3/5") and regenerate the data of its profile figure.

    python3 check/verify_profile.py          # run from Paper-random-order/; a few seconds, one core

This script is NOT part of any proof.  It evaluates explicit one-dimensional integrals in floating
point (adaptive quadrature, a fixed-step Simpson rule, and an integration of the frontier equation);
it does not produce interval-arithmetic enclosures.

Notation of Appendix D.  A pair type is theta = (u, p, v, s) with 0 <= u <= p <= v <= s:
    u   until this time the heavy item h fills the early buyer a' (u = 0: no early buyer),
    p   until this time h then acts as an ordinary item of the triangle (p = u: no ordinary window),
    v   from this time on the item z can only go to a (v = s: an ordinary row),
    s   the label: the time at which b is served and the frontier reaches a.
nu = 1 - (s - v) is the probability that z misses its private window (v, s).

  1. One pair: the probabilities pi_w, pi_b, pi_a and the return G of (D.3)-(D.4), checked against a
     direct integration of the case table (Table 1) over the arrival times (H, Z).
  2. The profile of Section D.4: number of pairs, x(1), full partners, reserve, and the ratio R;
     x(1) is evaluated in three ways.
  3. Feasibility: the supply is nonincreasing, all densities are nonnegative, the dials are ordered,
     and the placement and tail conditions hold with the slacks quoted in Proposition D.2.
  4. Writes figures/data/profile.dat and profile-after.dat (read by figures/fig-profile.tex).
     Columns: t, x, x', final buyers of class II, all final buyers, all designated buyers (the
     last three per unit time, cumulative), the supply w, and its class-I part.
"""
import os
import sys
from math import exp, log, e

import numpy as np
from scipy.integrate import quad, dblquad

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "figures", "data")
os.makedirs(DATA, exist_ok=True)

gam = 1 - 1 / e
trapz = getattr(np, "trapezoid", None) or np.trapz      # numpy 2 renamed trapz
g = lambda t: np.exp(t - 1)                    # value at time 1 of a unit booked at time t
failures = []


def check(name, ok):
    print(f"  [{'ok' if ok else 'FAIL'}] {name}")
    if not ok:
        failures.append(name)


# ==============================================================================================
# 1. One pair
# ==============================================================================================
def probs(u, p, v, s):
    """pi_w (b needs a tail item), pi_b (b ends up full), pi_a (a is filled by h or z)."""
    nu = 1 - (s - v)
    return (1 - s + p - u) * nu, 1 - s + (p - u) * nu, 1 - (1 - s + p) * nu


def kappa(u, p, v, s):
    """Change of x(1) per unit mass of pairs of this type, relative to the bare triangle."""
    pw, _, pa = probs(u, p, v, s)
    nu = 1 - (s - v)
    return u * g(u) + (g(p) - g(u)) + (pa - pw) * g(s) - ((1 + nu) * g(s) - 2 * g(v))


G = lambda u, p, v, s: kappa(u, p, v, s) + probs(u, p, v, s)[1]   # the return of a pair, (D.4)
delta = lambda u, p, v, s: gam - G(u, p, v, s)                     # its deficit
delta_plain = lambda s: delta(0.0, 0.0, s, s)


def G_by_cases(u, p, v, s):
    """The same return from the mechanics of Table 1: integrate what Greedy books over (H, Z)."""
    def value(Z, H):
        val = 0.0
        zin = v < Z < s
        if zin:
            val -= g(Z)                        # z is missing from the triangle at its arrival time
        if H < u:                              # h fills a': a deposit booked at u; b is blocked
            val += g(u) + (g(s) if zin else 0.0)
        elif H < p:                            # h fills the frontier buyer: booked on arrival
            val += g(H) + (g(s) if zin else 1 - g(s))     # z in: a prefilled, b stranded; else b served
        elif H < s:                            # h tries a; a is prefilled by h or by z
            val += g(s) + (g(H) if (zin and Z < H) else 0.0)   # h falls back if z came first
        else:                                  # h is late
            val += (g(s) + 1) if zin else (1 - g(s))      # z in: a prefilled, h fills b; else b served
        return float(val)
    tot = 0.0
    Hs = sorted(set([0.0, u, p, s, 1.0]))
    Zs = sorted(set([0.0, v, s, 1.0]))
    for h0, h1 in zip(Hs[:-1], Hs[1:]):
        for z0, z1 in zip(Zs[:-1], Zs[1:]):
            if p <= h0 and h1 <= s and v <= z0 and z1 <= s and max(h0, z0) < min(h1, z1):
                # the diagonal Z = H crosses this cell: split it into two smooth pieces
                mid = lambda H: min(max(H, z0), z1)
                tot += dblquad(value, h0, h1, lambda H: z0, mid, epsabs=1e-12)[0]
                tot += dblquad(value, h0, h1, mid, lambda H: z1, epsabs=1e-12)[0]
            else:
                tot += dblquad(value, h0, h1, lambda H: z0, lambda H: z1, epsabs=1e-12)[0]
    return tot


print("=== 1. one pair ===")
worst = 0.0
for typ in [(0, 0, .4, .4), (0, 0, .55, .7), (.2, .2, .55, .7), (0, .4, .6, .8), (.1, .45, .6, .8), (.05, .3, .3, .9),
            (.3, .3, .66, .745), (0, .7, .8, .85)]:
    a_, b_ = G(*typ), G_by_cases(*typ)
    worst = max(worst, abs(a_ - b_))
    print(f"  type (u,p,v,s) = {typ}: formula G = {a_:.10f}, integration over the cases = {b_:.10f}")
check(f"formula (D.4) agrees with the case table (largest difference {worst:.1e})", worst < 1e-9)
ss = np.linspace(0.001, 0.999, 999)
dp = np.array([delta_plain(s) for s in ss])
i = int(np.argmax(dp))
print(f"  plain pair: largest deficit {dp[i]:.4f} at s = {ss[i]:.3f}; delta(1/2) = {delta_plain(.5):.4f}; "
      f"zero at s = {ss[np.where(dp > 0)[0][-1]]:.3f}")
closed = lambda s: s * (1 - g(s)) - ((s - 1) * g(s) + exp(-1))      # s(1-g(s)) - int_0^s t g(t) dt
check("plain pair: gamma - G(s) = s (1 - g(s)) - int_0^s t g(t) dt",
      max(abs(delta_plain(s) - closed(s)) for s in ss) < 1e-12)

# ==============================================================================================
# 2. The profile of Section D.4
# ==============================================================================================
print("\n=== 2. the profile ===")
c1, q, T = 0.1782, 0.4126, 0.95
PIECES = [(0, .36, lambda t: .4126 + 0 * t), (.36, .50, lambda t: .4126 - .345 * (t - .36)),
          (.50, .67, lambda t: .2961 - .198 * (t - .50)), (.67, .705, lambda t: .2594 - 1.314 * (t - .67)),
          (.705, .95, lambda t: .21 + 0 * t)]
# side = +1: right limit at a breakpoint; side = -1: left limit
inside = lambda t, lo, hi, side: (lo <= t < hi) if side > 0 else (lo < t <= hi)


def w(t, side=+1):                             # total supply
    for lo, hi, f in PIECES:
        if inside(t, lo, hi, side):
            return float(f(t))
    return 0.0


# class I: pairs with an early buyer, indexed by u in [0, .36]; no ordinary window (p = u)
s1 = lambda u: .67 + u / 4
v1 = lambda u: .51 + u / 2
th1 = lambda u: (u, u, v1(u), s1(u))
m1 = lambda u: c1 * (.36 - u) / probs(*th1(u))[0]                 # pair mass per du
w1 = lambda s, side=+1: 4 * c1 * (.36 - 4 * (s - .67)) if inside(s, .67, .76, side) else 0.0   # their supply per ds
# class II: pairs without an early buyer, indexed by their label s in [0, .95)
v2 = lambda s, side=+1: s if inside(s, 0, .5, side) else (.5 if inside(s, .5, .72, side) else s - .05)
p2 = lambda s, side=+1: 1.6 * s - .66 if inside(s, .72, .95, side) else 0.0
th2 = lambda s, side=+1: (0.0, p2(s, side), v2(s, side), s)
m2 = lambda s, side=+1: (w(s, side) - w1(s, side)) / probs(*th2(s, side))[0]   # pair mass per ds
BR = [0, .36, .5, .67, .705, .72, .76, .95]    # breakpoints of class II


def Q(f, a, b):
    return quad(f, a, b, epsabs=1e-13, epsrel=1e-13, limit=200)[0] if b > a else 0.0


def Q2(f, a, b):                               # integral over labels, split at the breakpoints
    pts = [a] + [x for x in BR if a < x < b] + [b]
    return sum(Q(f, lo, hi) for lo, hi in zip(pts[:-1], pts[1:]))


def simpson(f, lo, hi, h=1e-4):                # f(x, side); composite Simpson rule on one smooth piece
    n = max(2, 2 * int(round((hi - lo) / h / 2)))
    xs = np.linspace(lo, hi, n + 1)
    ys = np.array([f(x, +1) for x in xs[:-1]] + [f(xs[-1], -1)])
    return (hi - lo) / n / 3 * (ys[0] + ys[-1] + 4 * ys[1:-1:2].sum() + 2 * ys[2:-1:2].sum())


def S2(f):                                     # the same integral over all labels, by Simpson
    return sum(simpson(f, lo, hi) for lo, hi in zip(BR[:-1], BR[1:]))


M1 = Q(m1, 0, .36)
M2 = Q2(m2, 0, .95)
X1 = Q(lambda u: m1(u) * kappa(*th1(u)), 0, .36)
X2 = Q2(lambda s: m2(s) * kappa(*th2(s)), 0, .95)
B1 = Q(lambda u: m1(u) * probs(*th1(u))[1], 0, .36)
B2 = Q2(lambda s: m2(s) * probs(*th2(s))[1], 0, .95)
M = M1 + M2
x1 = gam + X1 + X2
y1 = 1 - x1
L = q * log(q / y1) - q + y1 if q > y1 else 0.0
R = (x1 + B1 + B2 + L) / (1 + M)
# the same integrals with a fixed-step Simpson rule (step 1e-4 on each smooth piece)
M_s = simpson(lambda u, sd: m1(u), 0, .36) + S2(lambda s, sd: m2(s, sd))
X_s = (simpson(lambda u, sd: m1(u) * kappa(*th1(u)), 0, .36)
       + S2(lambda s, sd: m2(s, sd) * kappa(*th2(s, sd))))
B_s = (simpson(lambda u, sd: m1(u) * probs(*th1(u))[1], 0, .36)
       + S2(lambda s, sd: m2(s, sd) * probs(*th2(s, sd))[1]))
x1_s = gam + X_s
L_s = q * log(q / (1 - x1_s)) - q + (1 - x1_s)
R_s = (x1_s + B_s + L_s) / (1 + M_s)
print(f"  pairs per native buyer        M      = {M:.6f}   ({M1:.6f} with an early buyer, {M2:.6f} without)")
print(f"  full native buyers            x(1)   = {x1:.6f}   (the tail begins at 1 - q = {1-q:.4f})")
print(f"  full partners                        = {B1+B2:.6f}")
print(f"  used reserves                 L      = {L:.6f}")
print(f"  Greedy / OPT                         = {x1+B1+B2+L:.6f} / {1+M:.6f}")
print(f"  R                                    = {R:.9f}   (Simpson rule: {R_s:.9f})")
check("the two quadratures agree to 1e-9", abs(R - R_s) < 1e-9 and abs(M - M_s) < 1e-9)
check("R < 0.5998", R < 0.5998)
dsum = gam * M - (X1 + X2 + B1 + B2)
print(f"  per-pair form: gamma - R = {gam-R:.6f} = {M/(1+M):.4f} pairs per unit of OPT x average deficit {dsum/M:.4f}"
      f" - L/(1+M) = {L/(1+M):.1e}")
check("per-pair form of Lemma D.1 agrees with (D.11)", abs((gam - (dsum - L) / (1 + M)) - R) < 1e-12)
print("  groups of pairs (number per native buyer, average deficit):")
for name, lo, hi in [("no early buyer, labels [0, .5)", 0, .5), ("no early buyer, labels [.5, .72)", .5, .72),
                     ("no early buyer, labels [.72, .95)", .72, .95)]:
    mm = Q2(m2, lo, hi)
    dd = Q2(lambda s: m2(s) * delta(*th2(s)), lo, hi)
    print(f"     {name}: {mm:.4f}, {dd/mm:+.4f}")
d1 = Q(lambda u: m1(u) * delta(*th1(u)), 0, .36)
print(f"     early buyer, labels [.67, .76]: {M1:.4f}, {d1/M1:+.4f}")
print(f"     stranded partners: {M - (B1 + B2):.4f} per native buyer")


# ==============================================================================================
# 3. Feasibility, and the frontier
# ==============================================================================================
print("\n=== 3. feasibility ===")
ok = all(w(b_, -1) >= w(b_, +1) - 1e-15 for b_ in BR[1:]) and all(f(lo) >= f(hi) for lo, hi, f in PIECES)
check("the supply w is nonincreasing (pieces and jumps)", ok)
print("     left/right limits of w at the breakpoints: "
      + ", ".join(f"{b_}: {w(b_,-1):.4f}/{w(b_,+1):.4f}" for b_ in [.36, .5, .67, .705]))
grid = np.linspace(.67, .76, 901)
rest = min(w(s_, +1) - w1(s_, +1) for s_ in grid[:-1])
check(f"class II supply w - w1 is nonnegative on [.67, .76] (smallest value {rest:.6f})", rest > 0)
ok = all(0 <= p2(s_) <= v2(s_) <= s_ for s_ in np.linspace(0, .9499, 2000)) and \
     all(u_ <= v1(u_) <= s1(u_) for u_ in np.linspace(0, .36, 500))
check("the dials are ordered: u <= p <= v <= s for all types", ok)
check("all labels are at most T = 0.95 < 1", s1(.36) <= T)


def I_(t):                                     # heavy items that are in their ordinary window at time t
    lo = max(.72, (t + .66) / 1.6)
    return Q2(m2, lo, .95) if lo < .95 else 0.0


def K_(t, side=+1):                            # idle shortened rows, net of the fallbacks of h
    k = 0.0
    lo, hi = max(0.0, 4 * (t - .67)), min(.36, 2 * (t - .51))
    if hi > lo:
        k += Q(lambda u: m1(u) * (1 - t + v1(u)), lo, hi)
    if inside(t, .5, .72, side):
        k += (1.5 - t) * Q2(m2, t, .72)
    lo, hi = max(.72, t), min(.95, t + .05)
    if hi > lo:
        k += Q2(lambda s: m2(s) * (1 - t + s - .05), lo, hi)
    return k


def rates(t, side=+1):
    """Final buyers of class I and II, early buyers, prefilled final buyers, supply (all per unit time)."""
    be = m1(t) if inside(t, 0, .36, side) else 0.0
    b1 = pa1 = 0.0
    if inside(t, .67, .76, side):
        u = 4 * (t - .67)
        b1, pa1 = 4 * m1(u), probs(*th1(u))[2]
    b2 = m2(t, side) if inside(t, 0, .95, side) else 0.0
    pa2 = probs(*th2(t, side))[2]
    return b1, b2, be, b1 * pa1 + b2 * pa2, w(t, side)


KN = sorted(set(BR + [.492, .51, .556, .655, .69, .71, .77, .86, .90]))   # breakpoints and kinks of the forcing
x, rows, keep = 0.0, [], []
for lo, hi in zip(KN[:-1], KN[1:]):
    n = max(8, int(round((hi - lo) * 1600 / 2)) * 2)
    ts = np.linspace(lo, hi, n + 1)
    sides = [+1] * n + [-1]
    Rt = [rates(t, sd) for t, sd in zip(ts, sides)]
    It = np.array([I_(t) for t in ts])
    Kt = np.array([K_(t, sd) for t, sd in zip(ts, sides)])
    F = np.array([1 - r[4] + i_ - k_ + t * r[2] + r[3] for r, i_, k_, t in zip(Rt, It, Kt, ts)])
    hstep = ts[1] - ts[0]
    Gf = np.exp(ts - lo) * F                   # x(t) = e^{-(t-lo)} [x(lo) + int_lo^t e^{r-lo} F(r) dr], Simpson
    cum = np.zeros(n + 1)
    for j in range(0, n, 2):
        cum[j + 2] = cum[j] + hstep / 3 * (Gf[j] + 4 * Gf[j + 1] + Gf[j + 2])
        cum[j + 1] = cum[j] + hstep / 12 * (5 * Gf[j] + 8 * Gf[j + 1] - Gf[j + 2])
    xs = np.exp(-(ts - lo)) * (x + cum)
    for j, t in enumerate(ts):
        b1, b2, be, pf, w_ = Rt[j]
        xp = F[j] - xs[j]
        rows.append((t, xs[j], xp, b2, b1, be, xp - b1 - b2 - be, It[j], Kt[j], w_, w1(t, sides[j])))
        keep.append(j % 8 == 0 or j == n)     # for the figure: a thinned copy that keeps both limits at the kinks
    x = xs[-1]
rows = np.array(rows)
xT = x
x1_ode = 1 - (1 - xT) * exp(-(1 - T))
print(f"  frontier: x(T) = {xT:.6f}, x(1) = {x1_ode:.9f}; from the kernel: {x1:.9f} (difference {abs(x1_ode-x1):.1e})")
check("x(1) from the frontier equation agrees with the kernel to 1e-8", abs(x1_ode - x1) < 1e-8)
j0 = int(np.argmin(rows[:, 6]))
print(f"  smallest placement slack x' - beta_a - beta_a' = {rows[j0,6]:.6f} at t = {rows[j0,0]:.4f}")
check("placement: the slack is at least 6.9e-4 on [0, T]", rows[j0, 6] >= 6.9e-4)
print(f"  tail slack 1 - q - x(T) = {1-q-xT:.6f}")
check("tail: 1 - q - x(T) >= 0.015", 1 - q - xT >= 0.015)
check("the frontier is increasing on [0, T] (x' > 0.2)", rows[:, 2].min() > 0.2)
print(f"  the frontier enters the tail at time {1-log(q/y1):.4f} (after T), which gives L")
early = rows[rows[:, 0] <= .72]
print(f"  on [0, .72]: largest slack {early[:,6].max():.4f}, mean slack {trapz(early[:,6], early[:,0])/.72:.4f}; "
      f"designated ranks among the first x(.72) N = {1 - trapz(early[:,6], early[:,0])/early[-1,1]:.4f}")
print(f"  I(0) = {I_(0):.4f}; K(.5+) = {K_(.5):.4f}; jump of w at 1/2: {w(.5,-1)-w(.5,+1):.4f}")

# ==============================================================================================
# 4. Figure data
# ==============================================================================================
out = rows[np.array(keep)]
np.savetxt(os.path.join(DATA, "profile.dat"),
           np.column_stack([out[:, 0], out[:, 1], out[:, 2], out[:, 3], out[:, 3] + out[:, 4],
                            out[:, 3] + out[:, 4] + out[:, 5], out[:, 9], out[:, 10]]),
           fmt="%.6f", header="t x xp b2 b12 b12e w w1", comments="")
ta = np.linspace(T, 1, 21)
np.savetxt(os.path.join(DATA, "profile-after.dat"), np.column_stack([ta, 1 - (1 - xT) * np.exp(-(ta - T)),
                                                                     (1 - xT) * np.exp(-(ta - T))]),
           fmt="%.6f", header="t x xp", comments="")
print("\n  wrote figures/data/profile.dat and figures/data/profile-after.dat")

print("\nALL CHECKS PASSED" if not failures else "\nFAILED: " + "; ".join(failures))
sys.exit(1 if failures else 0)
