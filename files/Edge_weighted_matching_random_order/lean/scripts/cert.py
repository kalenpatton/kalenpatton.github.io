"""Exact Bernstein-form positivity certificates (helper for the Lean development).

A polynomial is a dict {exponent tuple: Fraction}.  `P` wraps it with operators so that
ordinary Python expressions can be evaluated on polynomials.
"""
from fractions import Fraction as Fr
from math import comb
import itertools


class P:
    def __init__(self, d, nv):
        self.d = {k: v for k, v in d.items() if v != 0}
        self.nv = nv

    @staticmethod
    def const(c, nv):
        return P({(0,) * nv: Fr(c)}, nv)

    @staticmethod
    def var(i, nv):
        e = [0] * nv
        e[i] = 1
        return P({tuple(e): Fr(1)}, nv)

    def _c(self, o):
        if isinstance(o, P):
            return o
        return P.const(o, self.nv)

    def __add__(self, o):
        o = self._c(o)
        d = dict(self.d)
        for k, v in o.d.items():
            d[k] = d.get(k, 0) + v
        return P(d, self.nv)

    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.d.items()}, self.nv)

    def __sub__(self, o):
        return self + (-self._c(o))

    def __rsub__(self, o):
        return self._c(o) + (-self)

    def __mul__(self, o):
        o = self._c(o)
        d = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                d[k] = d.get(k, 0) + v1 * v2
        return P(d, self.nv)

    __rmul__ = __mul__

    def __truediv__(self, o):
        return self * (Fr(1) / Fr(o))

    def __pow__(self, n):
        r = P.const(1, self.nv)
        for _ in range(n):
            r = r * self
        return r

    def is_zero(self):
        return not self.d


def homogenize(p, group, n):
    """Multiply every monomial by (sum of group vars)^(n - deg in group)."""
    nv = p.nv
    ssum = P({}, nv)
    for i in group:
        ssum = ssum + P.var(i, nv)
    pows = [P.const(1, nv)]
    out = P({}, nv)
    for k, v in p.d.items():
        dg = sum(k[i] for i in group)
        if dg > n:
            raise ValueError("degree too small")
        while len(pows) <= n - dg:
            pows.append(pows[-1] * ssum)
        out = out + P({k: v}, nv) * pows[n - dg]
    return out


def group_degree(p, group):
    return max((sum(k[i] for i in group) for k in p.d), default=0)


def certify(p, groups, max_elev=12, verbose=True):
    """p: polynomial; groups: list of index lists (simplex groups; the variables of each
    group sum to 1).  Returns the homogenized polynomial with nonnegative coefficients,
    or None."""
    base = [group_degree(p, g) for g in groups]
    for elev in range(max_elev + 1):
        q = p
        for g, b in zip(groups, base):
            q = homogenize(q, g, b + elev)
        mn = min(q.d.values()) if q.d else 0
        if mn >= 0:
            if verbose:
                print(f"  certificate found: elevation {elev}, {len(q.d)} terms")
            return q
    if verbose:
        neg = sorted((v, k) for k, v in q.d.items() if v < 0)[:3]
        print("  NO certificate; most negative:", [(float(v), k) for v, k in neg])
    return None


def lean_num(v):
    v = Fr(v)
    if v.denominator == 1:
        return f"{v.numerator}"
    return f"{v.numerator} / {v.denominator}"


def lean_sum(q, names, per_line=3):
    terms = []
    for k in sorted(q.d):
        v = q.d[k]
        fac = []
        for nme, e in zip(names, k):
            if e == 1:
                fac.append(nme)
            elif e > 1:
                fac.append(f"{nme} ^ {e}")
        c = lean_num(v)
        if v.denominator != 1:
            c = f"({c})"
        terms.append(" * ".join([c] + fac))
    lines = []
    for i in range(0, len(terms), per_line):
        lines.append(" + ".join(terms[i:i + per_line]))
    return "\n      + ".join(lines)


def triangle_bary(verts):
    """verts: three points (x, y).  Returns the affine maps: x, y in terms of
    barycentric coordinates (l0, l1, l2), and l_i as affine functions of (x, y)
    given as coefficient triples (c0, cx, cy)."""
    (x0, y0), (x1, y1), (x2, y2) = [(Fr(a), Fr(b)) for a, b in verts]
    det = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)
    # l1, l2 from solving; l0 = 1 - l1 - l2
    l1 = (-(x0 * (y2 - y0) - y0 * (x2 - x0)) / det, (y2 - y0) / det, -(x2 - x0) / det)
    l2 = ((x0 * (y1 - y0) - y0 * (x1 - x0)) / det, -(y1 - y0) / det, (x1 - x0) / det)
    l0 = (1 - l1[0] - l2[0], -l1[1] - l2[1], -l1[2] - l2[2])
    return (x0, x1, x2), (y0, y1, y2), (l0, l1, l2)


def float_eval(q, vals):
    tot = 0.0
    for k, v in q.d.items():
        term = float(v)
        for x, e in zip(vals, k):
            term *= x ** e
        tot += term
    return tot
