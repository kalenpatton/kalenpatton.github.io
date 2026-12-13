#!/usr/bin/env python3
"""Sanity checks for the proof of the hidden-target lemma (Section 5 and Appendix B).

Three parts; the whole script runs in a few seconds on one core.

  Part I    Exact rational arithmetic: every algebraic identity that the proof of the
            scalar inequality (Appendix B) states without derivation, evaluated at random
            rational points.
  Part II   Floating point: the inequalities of Appendix B on grids (a plausibility
            scan, not a proof).
  Part III  Floating point: the identities and inequalities of Section 5 on small random
            joint laws of (X, T), and the lemma itself by brute force over all orders.

Nothing here is part of the proof.  The proof in the paper is by hand; this script only
guards against typos in the formulas.  Standard library + numpy.
"""
import itertools
import math
import random
import sys
from fractions import Fraction as Fr

import numpy as np

random.seed(20261213)
KAPPA = Fr(3, 4)          # the constant kappa of the paper


# ----------------------------------------------------------------------------------------
# the comparison function psi_v and the pair (alpha_v, beta_v); generic in the number type
# ----------------------------------------------------------------------------------------
def Uc(v, upper):
    return (Fr(3, 2) - Fr(13, 14) * v) if upper else 0 * v


def Wc(v, upper):
    return (2 + Fr(4, 3) * v) if upper else (Fr(2, 3) + 2 * v)


def Vc(v, upper):
    return Wc(v, upper) - Uc(v, upper)


def Dc(v, r):
    up = r > 1
    return Wc(v, up) + Uc(v, up) * (r - 1)


def psi(v, r):
    return (r - 1) ** 2 / Dc(v, r)


def phi(v, r):                     # psi'
    up = r > 1
    p = (r - 1) / Dc(v, r)
    return p * (2 - Uc(v, up) * p)


def chi(v, r):                     # psi - r psi'
    up = r > 1
    p = (r - 1) / Dc(v, r)
    return -p * (2 + Vc(v, up) * p)


def bpar(v, u):
    return v / (KAPPA + v) if u < 0 else Fr(1, 3)


def alpha(v, u):
    b = bpar(v, u)
    return (1 - b) * u * u / (1 - b * u)


def beta_float(v, g):
    k = float(KAPPA)
    if g < 0:
        return (k + v) * g * g / (math.sqrt(k) + math.sqrt(max(k + v * g, 0.0))) ** 2
    return 3 * g * g / 8


def lam(v):
    return v * (1 - v)


def Delta(t, s, r):
    return (lam(t) * psi(t, r) - lam(s) * psi(s, r)) / (t - s)


def Rscalar(t, s, q, r, beta_val, first=False):
    """The quantity R of the scalar inequality; beta_val stands for beta_s(psi_s'(r))."""
    u = 1 - q * r / t
    if first:                      # k = 1: s = 0 and C = Delta alone
        C = Delta(t, 0 * t, r)
    else:
        C = Delta(t, s, r) + (1 - s) * chi(s, r) * (t * u - 1 + r) + r * s * (1 - s) * beta_val
    return (t - q) * t * u - t * t * (1 - q) * alpha(t, u) - q * C


def rnd(lo, hi, den=997):
    lo, hi = Fr(lo), Fr(hi)
    return lo + (hi - lo) * Fr(random.randint(1, den - 1), den)


ok_all = True


def report(name, ok, extra=""):
    global ok_all
    ok_all &= bool(ok)
    print(f"  [{'ok' if ok else 'FAIL'}] {name}{(' -- ' + extra) if extra else ''}")


# ========================================================================================
print("Part I: exact identities at random rational points")
# ========================================================================================
N_PTS = 200

# (a) derivative formulas for psi (difference quotient identity, exact):  psi is a rational
#     function on each side, so we check phi and chi through the closed forms of psi', psi''.
ok = True
for _ in range(N_PTS):
    v = rnd(0, 1)
    for r in (rnd(0, 1), rnd(1, 6)):
        up = r > 1
        U, W, V, D = Uc(v, up), Wc(v, up), Vc(v, up), Dc(v, r)
        dpsi = (2 * (r - 1) * D - (r - 1) ** 2 * U) / D ** 2       # quotient rule
        ok &= dpsi == phi(v, r)
        ok &= psi(v, r) - r * dpsi == chi(v, r)
        # psi'' = 2 W^2 / D^3  (derivative of dpsi by the quotient rule)
        num, den = 2 * (r - 1) * D - (r - 1) ** 2 * U, D ** 2
        d2 = ((2 * D + 2 * (r - 1) * U - 2 * (r - 1) * U) * den - num * 2 * D * U) / den ** 2
        ok &= d2 == 2 * W ** 2 / D ** 3
        ok &= D == U * r + V
report("psi' = p(2-Up), chi = -p(2+Vp), psi'' = 2W^2/D^3", ok)

# (b) the rewriting (B.3) of R/(tq); beta is treated as a free rational parameter
ok = True
for _ in range(N_PTS):
    t = rnd(0, 1)
    s = rnd(t / 2, t)
    q = rnd(0, 1)
    r = random.choice([rnd(0, 1), rnd(1, 5)])
    bv = rnd(0, 3)
    up = r > 1
    u = 1 - q * r / t
    b = bpar(t, u)
    h = 1 - s
    D, U, V, W = Dc(s, r), Uc(s, up), Vc(s, up), Wc(s, up)
    p = (r - 1) / D
    rhs = (p * p * (Dc(Fr(1), r) * D / Dc(t, r) + h * r * W / t) - h * s * r / t * bv
           + p * (D + h * (2 + V * p)) * u + ((1 - b) * t + b * r) / (1 - b * u) * u * u)
    ok &= Rscalar(t, s, q, r, bv) / (t * q) == rhs
report("rewriting of R/(tq)  [eq. (B.3)]", ok)

# (c) first step: closed form of R
ok = True
for _ in range(N_PTS):
    n = random.randint(2, 40)
    t = Fr(1, n)
    q = rnd(0, 1)
    r = (1 - t) / (1 - q)
    u = 1 - q * r / t
    ok &= t * u == 1 - r
    b = bpar(t, u)
    closed = q * (1 - t) * (1 - r) ** 2 * (1 / (t / b + r - 1) - 1 / Dc(t, r))
    ok &= Rscalar(t, 0 * t, q, r, 0, first=True) == closed
report("first step: R = q(1-t)(1-r)^2 (1/(t/b+r-1) - 1/D_t)", ok)

# (d) lower side
ok = True
for _ in range(N_PTS):
    t = rnd(0, 1)
    d = t - Fr(1, 3)
    s = t / 2
    V, Vt, h = Fr(2, 3) + 2 * s, Fr(2, 3) + 2 * t, 1 - s
    A = 17 * V / (7 * Vt)
    paren = (V + h) ** 2 / A + h * t / (Fr(2, 3) + s / 2)
    lhs = Fr(4, 3) * (1 + 2 * t) - paren
    ok &= lhs == (-567 * d ** 4 + 6615 * d ** 3 + 9657 * d ** 2 - 159 * d + 54) / (
        306 * (3 * t + 2) * (3 * t + 8))
    # 9 t G at s = t
    s = t
    V, h = Fr(2, 3) + 2 * s, 1 - s
    Q = h / t * (Fr(2, 3) + s / 2)
    G = 4 * (t + Fr(1, 2)) * Q - (Fr(8, 3) - t * V) ** 2
    ok &= 9 * t * G == (1 - t) * (3 * t + 4) * (12 * t * (t - Fr(1, 2)) ** 2 + 16 * t * t - 13 * t + 3)
    # P(u) and the boundary u = 1
    s = rnd(t / 2, t)
    V, h = Fr(2, 3) + 2 * s, 1 - s
    A = 17 * V / (7 * Vt)
    Q = h / t * (Fr(2, 3) + s / 2)
    a, M = A / V, V + h
    u = rnd(0, 1)
    z = V * u                                                       # r = 0
    F0 = A - (V + h) * z + (2 * t) / (3 - u) * z * z
    ok &= (3 - u) * F0 / V == 3 * a - (a + 3 * M) * u + (M + 2 * t * V) * u * u
    z = V + rnd(0, 4)                                               # u = 1, r = 1 - V/z
    r = 1 - V / z
    F1 = A + Q * r - (V + h + h * r) * z + (2 * t + r) / 2 * z * z
    F00 = A - (V + h) * V + t * V * V
    ok &= F1 == F00 + (z - V) * ((t + Fr(1, 2)) * z + Q / z + t * V - Fr(8, 3))
    # the tangent/secant comparison at s = t/2
    lhs = (Fr(23, 10) - 2 * t / 5) - 2 * (Fr(3, 8) + t / 4) * (Fr(8, 3) - t * (Fr(2, 3) + t))
    ok &= lhs == (30 * t ** 3 + 65 * t ** 2 - 74 * t + 18) / 60
report("lower side: the five identities", ok)

# (e) upper side
ok = True
for _ in range(N_PTS):
    t = rnd(0, 1)
    s = rnd(t / 2, t)
    x = rnd(0, 8)
    h = 1 - s
    U, W = Uc(s, True), Wc(s, True)
    V = W - U
    D = W + U * x
    p = x / D
    K = 2 + V * p
    ok &= D ** 2 * ((Fr(7, 4) + x) * (Fr(7, 4) - h * p * K) - (Fr(7, 4) + 5 * s * p / 3) ** 2) == x * x * (
        (121 * s * s - 108 * s + 27) / Fr(72) + x * (643 * s * s - 598 * s + 147) / Fr(336))
    Nn = 7 + x + p * (W - 4 * h - h * V * p)
    ok &= 2 * (Fr(7, 4) + x) - p * (D + h * K) + 2 * (Fr(7, 4) + 5 * s * p / 3) == Nn
    ok &= Nn - 7 == p * (2 * (W - 2 * h) + (U - h * V / D) * x)
    ok &= U * W - h * V == W * (Fr(1, 2) + s / 14) + h * U
    C = W + 2 * h
    bb = h * V

    def J(pp):
        return ((C - 7 * U) ** 2 / 7 + (C * C / (7 * W) * (1 - U * pp) + U * U * pp) * (W - 4 * h - bb * pp)
                - bb * (2 * (C / W * (1 - U * pp) + U * pp) + bb * pp * (1 - U * pp) / W))

    ok &= ((C * C / 7 + U * U * x) * Nn - (D + h * K) ** 2) / x == J(p)
    # J is a quadratic in p: recover its leading coefficient from three values
    lead = (J(Fr(2)) - 2 * J(Fr(1)) + J(Fr(0))) / 2
    ok &= lead == -bb * U * (U * W - C * C / 7 - bb) / W
    ok &= U * W - C * C / 7 - bb == (121 * s * s - 108 * s + 27) / Fr(126)
    ok &= J(Fr(0)) == (1438 * s ** 3 + 4359 * s ** 2 - 5040 * s + 1323) / (252 * (2 * s + 3))
    ok &= J(1 / U) == (1687 * s * s - 1578 * s + 387) / Fr(252)
    ok &= (1 + x) * (2 - U * p) ** 2 == 4 + x + (3 * V - U) * p - U * V * p * p
    ok &= 3 * V - U == 54 * s / 7
    # the comparison of D_1 D / D_t with its two extreme parts
    U1, W1, Ut, Wt = Uc(Fr(1), True), Wc(Fr(1), True), Uc(t, True), Wc(t, True)
    D1, Dt = W1 + U1 * x, Wt + Ut * x
    ok &= D1 * D / Dt - W1 * W / Wt - x * U1 * U / Ut == x * (W1 * Ut - U1 * Wt) * (U * Wt - W * Ut) / (
        Wt * Ut * Dt)
report("upper side: N, J, (1+x)(2-Up)^2, D_1D/D_t", ok)


def A0Q0(t, s):
    h, kap = 1 - s, KAPPA
    U, W = Uc(s, True), Wc(s, True)
    W1, Wt = Wc(Fr(1), True), Wc(t, True)
    C, m = W + 2 * h, 3 * h * s / 8
    return t * W1 * W / Wt + h * W - ((kap + t) * C * C / 7 + 4 * m + Fr(1, 6))


def A1Q1(t, s, lower_bound=False):
    h, kap = 1 - s, KAPPA
    U, W = Uc(s, True), Wc(s, True)
    U1, Ut = Uc(Fr(1), True), Uc(t, True)
    m = 3 * h * s / 8
    Q1 = (kap + t) * U * U + m + s * s * h / 3
    if lower_bound:               # t/U_t replaced by 3t/2 - 7/26
        return h * W + U1 * U * (3 * t / 2 - Fr(7, 26)) - Q1
    return t * U1 * U / Ut + h * W - Q1


ok = True
for _ in range(N_PTS):
    s = rnd(0, 1)
    ok &= A0Q0(s, s) == (15 - 69 * s + 111 * s * s - 8 * s ** 3) / Fr(126)
    ok &= A0Q0(Fr(1), s) == (s * s + 9 * s - 3) / Fr(18)
    ok &= A1Q1(s, s) == (1 - s) * (1244 * s * s - 749 * s + 735) / Fr(2352)
    s = rnd(0, Fr(1, 2))
    y = 4 * s - 1
    ok &= 3024 * Wc(2 * s, True) * A0Q0(2 * s, s) == 1100 - 49 * y - 246 * y ** 2 + 179 * y ** 3 - 4 * y ** 4
    ok &= A1Q1(2 * s, s, lower_bound=True) == (1491 + 2652 * y + 30511 * y ** 2 - 10634 * y ** 3) / Fr(489216)
report("upper side: intercept and slope formulas", ok)

# ========================================================================================
print("Part II: inequalities on grids (floating point)")
# ========================================================================================
kap = 0.75


def f_Uc(v, up):
    return np.where(up, 1.5 - 13.0 / 14.0 * v, 0.0)


def f_Wc(v, up):
    return np.where(up, 2 + 4.0 / 3.0 * v, 2.0 / 3.0 + 2 * v)


def f_D(v, r):
    up = r > 1
    return f_Wc(v, up) + f_Uc(v, up) * (r - 1)


def f_psi(v, r):
    return (r - 1) ** 2 / f_D(v, r)


def f_phi(v, r):
    up = r > 1
    p = (r - 1) / f_D(v, r)
    return p * (2 - f_Uc(v, up) * p)


def f_chi(v, r):
    up = r > 1
    p = (r - 1) / f_D(v, r)
    return -p * (2 + (f_Wc(v, up) - f_Uc(v, up)) * p)


def f_alpha(v, u):
    b = np.where(u < 0, v / (kap + v), 1.0 / 3.0)
    return (1 - b) * u * u / (1 - b * u)


def f_beta(v, g):
    neg = (kap + v) * g * g / (np.sqrt(kap) + np.sqrt(np.maximum(kap + v * g, 0.0))) ** 2
    return np.where(g < 0, neg, 3 * g * g / 8)


def f_R(t, s, q, r):
    u = 1 - q * r / t
    Dl = (t * (1 - t) * f_psi(t, r) - s * (1 - s) * f_psi(s, r)) / (t - s)
    C = Dl + (1 - s) * f_chi(s, r) * (t * u - 1 + r) + r * s * (1 - s) * f_beta(s, f_phi(s, r))
    return (t - q) * t * u - t * t * (1 - q) * f_alpha(t, u) - q * C


# (5.10): g u <= alpha_v(u) + beta_v(g) whenever kappa + v g >= 0 and u <= 1
vv = np.linspace(0.0, 1.0, 41)[:, None, None]
uu = np.concatenate([-np.logspace(-3, 3, 60)[::-1], np.linspace(0, 1, 41)])[None, :, None]
gg = np.concatenate([-np.logspace(-3, 3, 60)[::-1], np.linspace(0, 30, 121)])[None, None, :]
valid = (kap + vv * gg >= 0) & (uu <= 1)
gap = f_alpha(vv, uu) + f_beta(vv, gg) - gg * uu
report("Young-type inequality (5.10)", bool(np.all(gap[np.broadcast_to(valid, gap.shape)] >= -1e-9)),
       f"min gap {gap[np.broadcast_to(valid, gap.shape)].min():.2e}")

# the scalar inequality itself, k >= 2: t/2 <= s < t <= 1, 0 < q <= 1, r > 0
tt = np.linspace(0.02, 1.0, 50)[:, None, None, None]
frac = np.linspace(0.5, 0.999, 26)[None, :, None, None]
ss = tt * frac
qq = np.linspace(0.005, 1.0, 60)[None, None, :, None]
rr = np.concatenate([np.linspace(0.0, 1.0, 61), 1 + np.logspace(-3, 4, 90)])[None, None, None, :]
Rv = f_R(tt, ss, qq, rr)
report("scalar inequality R >= 0 for k >= 2 (grid of %d points)" % Rv.size, bool(Rv.min() >= -1e-9),
       f"min R {Rv.min():.3e}")
# discrete levels t = k/n, s = (k-1)/n for small n, fine in (q, r)
worst = 0.0
for n in range(2, 13):
    for k in range(2, n + 1):
        t, s = k / n, (k - 1) / n
        Rv = f_R(t, s, np.linspace(0.002, 1, 300)[:, None],
                 np.concatenate([np.linspace(0, 1, 201), 1 + np.logspace(-4, 5, 300)])[None, :])
        worst = min(worst, Rv.min())
report("scalar inequality at the levels t=k/n, n <= 12", worst >= -1e-9, f"min R {worst:.3e}")

# lower side: F >= 0 (B.4) on 0 <= r <= 1, 0 <= u <= 1
tt = np.linspace(0.02, 1.0, 50)[:, None, None, None]
ss = tt * np.linspace(0.5, 1.0, 26)[None, :, None, None]
r = np.linspace(0.0, 1.0, 51)[None, None, :, None]
z = np.linspace(0.0, 40.0, 801)[None, None, None, :]
V, Vt, h = 2.0 / 3 + 2 * ss, 2.0 / 3 + 2 * tt, 1 - ss
A, Q = 17 * V / (7 * Vt), h / tt * (2.0 / 3 + ss / 2)
u = (1 - r) * z / V
Fv = A + Q * r - (V + h + h * r) * z + (2 * tt + r) / (3 - np.minimum(u, 1.0)) * z * z
Fv = np.where(u <= 1, Fv, np.inf)      # points with u > 1 are outside the range of (B.4)
report("lower side: F >= 0  [eq. (B.4)]", bool(Fv.min() >= -1e-9), f"min F {Fv.min():.3e}")

# upper side: (B.5) and the affine estimate (B.6)
tt = np.linspace(0.02, 1.0, 60)[:, None, None]
ss = tt * np.linspace(0.5, 1.0, 31)[None, :, None]
x = np.logspace(-4, 5, 400)[None, None, :]
h = 1 - ss
U, W = 1.5 - 13.0 / 14 * ss, 2 + 4.0 / 3 * ss
V = W - U
D = W + U * x
p = x / D
K = 2 + V * p
Nn = 7 + x + p * (W - 4 * h - h * V * p)
m = 3 * h * ss / 8
D1, Dt = (2 + 4.0 / 3) + (1.5 - 13.0 / 14) * x, (2 + 4.0 / 3 * tt) + (1.5 - 13.0 / 14 * tt) * x
lhs = (kap + tt) * (D + h * K) ** 2 / Nn + m * (1 + x) * (2 - U * p) ** 2
rhs = tt * D1 * D / Dt + h * (1 + x) * W
report("upper side: inequality (B.5)", bool(np.all(rhs - lhs >= -1e-9 * (1 + x))),
       f"min (rhs-lhs)/(1+x) {((rhs - lhs) / (1 + x)).min():.3e}")
C = W + 2 * h
aff = C * C / 7 + U * U * x - (D + h * K) ** 2 / Nn
report("upper side: affine estimate (B.6)", bool(np.all(aff >= -1e-9 * (1 + x))),
       f"min slack/(1+x) {(aff / (1 + x)).min():.3e}")
report("upper side: N >= 7", bool(Nn.min() >= 7 - 1e-12), f"min N {Nn.min():.6f}")

# ========================================================================================
print("Part III: Section 5 on small random joint laws")
# ========================================================================================


def check_instance(n, alph, rng):
    rho = 1 - 1.0 / n
    # random joint law of (x_1..x_n, T) with full support (so that it is nondegenerate)
    shape = (alph,) * n + (n,)
    P = rng.random(shape) ** rng.choice([1, 3, 6])
    P /= P.sum()
    labels = list(range(n))
    subsets = [S for k in range(n + 1) for S in itertools.combinations(labels, k)]

    def marg(S):
        """P[X_S = x_S, T = j] as an array indexed by (x_S..., j)."""
        axes = tuple(i for i in labels if i not in S)
        return P.sum(axis=axes) if axes else P

    # a[S][x_S][j] posterior, f[S][x_S]
    post, prob, f, q = {}, {}, {}, {}
    for S in subsets:
        mg = marg(S)
        prob[S] = mg.sum(axis=-1)
        post[S] = mg / prob[S][..., None]
        q[S] = post[S][..., list(S)].sum(axis=-1) if S else np.zeros(prob[S].shape)

    def restrict(arr, S, j):
        """A function of x_{S\\j}, broadcast to the index set of x_S."""
        pos = S.index(j)
        return np.expand_dims(arr, pos)

    for S in subsets:
        k = len(S)
        if k == 0:
            f[S] = np.ones(prob[S].shape)
            continue
        acc = 0.0
        for j in S:
            Sj = tuple(i for i in S if i != j)
            acc = acc + (1 - post[S][..., j]) * restrict(f[Sj], S, j)
        f[S] = acc / (k * rho)

    def Y(S):
        acc = 0.0
        for j in S:
            Sj = tuple(i for i in S if i != j)
            acc = acc + (f[S] - restrict(f[Sj], S, j))
        return acc if S else np.zeros(prob[S].shape)

    def level(k):
        return [S for S in subsets if len(S) == k]

    def Elevel(k, fun):
        Ss = level(k)
        return sum((prob[S] * fun(S)).sum() for S in Ss) / len(Ss)

    errs = []
    # identity (5.3): Y = t f - sum_j p_j f_j
    for S in subsets:
        if not S:
            continue
        t = len(S) / n
        alt = t * f[S] - sum(post[S][..., j] * restrict(f[tuple(i for i in S if i != j)], S, j) for j in S)
        errs.append(np.abs(Y(S) - alt).max())
    M = [Elevel(k, lambda S: f[S]) for k in range(n + 1)]
    H = [Elevel(k, lambda S: (len(S) / n - q[S]) * f[S]) / (1 - k / n) for k in range(n)]
    for k in range(1, n + 1):
        errs.append(abs(M[k] - (M[k - 1] - H[k - 1] / (n - 1))))
    XY = [Elevel(k, lambda S: (len(S) / n - q[S]) * Y(S)) for k in range(n + 1)]
    for k in range(1, n):
        errs.append(abs(XY[k] / k - (1 - k / n) * (H[k] - H[k - 1])))
    errs.append(abs(XY[n]))
    total = sum(XY[k] / (k / n) for k in range(1, n + 1))
    errs.append(abs(total - sum(H[1:])))
    errs.append(abs(total - (n - 1) * (1 - M[n])))

    # the lemma by brute force over all orders (n <= 5)
    brute = 0.0
    for perm in itertools.permutations(labels):
        val = np.ones(P.shape[:-1])
        for k in range(1, n + 1):
            S = tuple(sorted(perm[:k]))
            pk = post[S][..., perm[k - 1]]
            # broadcast to the full index set
            idx = [slice(None) if i in S else None for i in labels]
            val = val * (1 - pk[tuple(idx)])
        brute += (val * P.sum(axis=-1)).sum()
    brute /= math.factorial(n)
    errs.append(abs(brute - rho ** n * M[n]))

    # potential: Pi_k and the one-step inequality (5.8); then the chain (5.11)-(5.12)
    def Ecirc(k, fun):
        """Experiment at level k: T = j, S^- uniform (k-1)-subset of the others."""
        tot = 0.0
        cnt = math.comb(n - 1, k - 1)
        for j in labels:
            others = [i for i in labels if i != j]
            for Sm in itertools.combinations(others, k - 1):
                Sp = tuple(sorted(Sm + (j,)))
                wgt = marg(Sp)[..., j]                       # P[X_{S+} = x, T = j]
                tot += (wgt * fun(Sp, Sm, j)).sum() / cnt
        return tot

    Pi = [0.0] * (n + 1)
    viol = 0.0
    for k in range(1, n + 1):
        t, s = k / n, (k - 1) / n

        def pot(Sp, Sm, j, t=t):
            A, B = f[Sp], restrict(f[Sm], Sp, j)
            return A * f_psi(t, B / A)

        Pi[k] = t * (1 - t) * Ecirc(k, pot)

        def rhs(Sp, Sm, j, t=t, s=s, k=k):
            A, B = f[Sp], restrict(f[Sm], Sp, j)
            r = B / A
            if k == 1:
                return A * (t * (1 - t) * f_psi(t, r)) / t
            Dl = (t * (1 - t) * f_psi(t, r) - s * (1 - s) * f_psi(s, r)) / (t - s)
            return (A * Dl + (1 - s) * f_chi(s, r) * (Y(Sp) - A + B)
                    + (1 - s) * f_phi(s, r) * restrict(Y(Sm), Sp, j))

        viol = max(viol, n * (Pi[k] - Pi[k - 1]) - Ecirc(k, rhs))
    errs.append(abs(Pi[n]))

    # (5.11): 0 <= sum_k E[(f/t){t^2(1-q) alpha_t(L/t) + sum_j p_j C(r_j, L)}], and the final
    # comparison sum_k E[(t-q) Y]/t >= that sum (which is implied by the scalar inequality)
    tot_chain = 0.0
    for k in range(1, n + 1):
        t, s = k / n, (k - 1) / n
        for S in level(k):
            L = Y(S) / f[S]
            term = t * t * (1 - q[S]) * f_alpha(t, L / t)
            for j in S:
                Sj = tuple(i for i in S if i != j)
                r = restrict(f[Sj], S, j) / f[S]
                if k == 1:
                    C = (1 - t) * f_psi(t, r)
                else:
                    Dl = (t * (1 - t) * f_psi(t, r) - s * (1 - s) * f_psi(s, r)) / (t - s)
                    C = Dl + (1 - s) * f_chi(s, r) * (L - 1 + r) + r * s * (1 - s) * f_beta(s, f_phi(s, r))
                term = term + post[S][..., j] * C
            tot_chain += (prob[S] * f[S] / t * term).sum() / len(level(k))
    return max(errs), viol, tot_chain, total, M[n]


rng = np.random.default_rng(7)
max_err, max_viol, min_chain, min_gap, max_M = 0.0, -1.0, 1.0, 1.0, 0.0
count = 0
for n, alph, reps in ((2, 2, 60), (2, 3, 40), (3, 2, 60), (3, 3, 30), (4, 2, 40), (5, 2, 12)):
    for _ in range(reps):
        e, v, s_chain, tot, Mn = check_instance(n, alph, rng)
        max_err, max_viol = max(max_err, e), max(max_viol, v)
        min_chain, min_gap, max_M = min(min_chain, s_chain), min(min_gap, tot - s_chain), max(max_M, Mn)
        count += 1
report(f"identities (5.2)-(5.6) and brute-force product on {count} random laws", max_err < 1e-9,
       f"max error {max_err:.1e}")
report("one-step potential inequality (5.8)", max_viol < 1e-9, f"max violation {max_viol:.1e}")
report("chain (5.11) >= 0 and sum E[(t-q) Y]/t >= (5.11)", min_chain > -1e-9 and min_gap > -1e-9,
       f"min of (5.11) {min_chain:.2e}, min gap {min_gap:.2e}")
report("the lemma: M_n <= 1, i.e. E prod (1-p_k) <= (1-1/n)^n", max_M <= 1 + 1e-12, f"max M_n {max_M:.6f}")

print("ALL CHECKS PASSED" if ok_all else "SOME CHECKS FAILED")
sys.exit(0 if ok_all else 1)
