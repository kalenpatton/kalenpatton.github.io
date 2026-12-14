"""Generate RandomOrderCert/Profile/Pieces/*.lean and RandomOrderCert/Profile/Sum.lean:
certified polynomial enclosures of the integrands of Appendix D.4.

Usage:  python3 gen_profile.py [output directory]      (default: ../RandomOrderCert/Profile)

The measure mu* is cut into 8 pieces: class I (u in [0, 0.36]) and the seven intervals of the
label s of class II between 0, 0.36, 0.5, 0.67, 0.705, 0.72, 0.76, 0.95.  On each piece, in the
normalized variable x in [0, 1], and for each of the three integrands

    M:  1 * rho,      B:  pi_b * rho,      X:  (G - pi_b) * rho,      rho = dn / pi_w,

the script finds polynomials Q_lo, Q_hi with  Q_lo * pi_w <= (b - a) * dn * F <= Q_hi * pi_w
on [0, 1].  For X the exponentials are first replaced by their Taylor polynomial with 13 terms,
and the error is added.  The polynomials come from a linear program (maximize / minimize the
integral of Q subject to nonnegative Bernstein coefficients of the difference), which is
solved in floating point; the solution is rounded to 12 decimals and the inequality is then
re-verified in exact rational arithmetic.  Lean checks each certificate again (`ring` for the
identity, `positivity` for the sign), so nothing in this script has to be trusted.  A different
LP solver may return different polynomials; any output that Lean accepts is a valid certificate.

Requires numpy and scipy.  Runs in a few seconds.
"""
import sys
from fractions import Fraction as Fr
from math import comb, factorial
import numpy as np
from scipy.optimize import linprog

# ---------- exact univariate polynomials in x (lists, constant term first) ----------
def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
def pmul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r
def psc(c, a): return [Fr(c) * x for x in a]
def psub(a, b): return padd(a, psc(-1, b))
def const(c): return [Fr(c)]
def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a
def to_bern(a, Dg):
    a = list(a) + [Fr(0)] * (Dg + 1 - len(a))
    return [sum(Fr(comb(i, k), comb(Dg, k)) * a[k] for k in range(i + 1)) for i in range(Dg + 1)]

NT = 13
RHO = Fr(NT + 1, factorial(NT) * NT)
def taylor(tau):                              # expT(tau - 1) as a polynomial in x
    y = psub(tau, const(1)); r = [Fr(0)]; pw = [Fr(1)]
    for m in range(NT):
        r = padd(r, psc(Fr(1, factorial(m)), pw)); pw = pmul(pw, y)
    return r

# ---------- Lean text helpers ----------
def num(v):
    v = Fr(v)
    if v.denominator == 1: return str(v.numerator)
    return f"({v.numerator} / {v.denominator})" if v > 0 else f"(-{-v.numerator} / {v.denominator})"
def decs(v):                                  # exact decimal text of a Fraction with denominator 10^k
    v = Fr(v); sgn = "-" if v < 0 else ""; v = abs(v)
    k = 0
    while (v * 10**k).denominator != 1: k += 1
    n = (v * 10**k).numerator
    if k == 0: return f"{sgn}{n}"
    s = str(n).rjust(k + 1, "0")
    return f"{sgn}{s[:-k]}.{s[-k:]}"
def decp(v):                                  # the same, in parentheses if negative (function arguments)
    t = decs(v)
    return f"({t})" if t.startswith("-") else t
def bern_sum(E, Dg, per_line=3):
    """Lean text of sum_i b_i C(Dg,i) x^i y^(Dg-i) (y = 1 - x), requires all b_i >= 0."""
    b = to_bern(E, Dg)
    assert min(b) >= 0, float(min(b))
    terms = []
    for i, c in enumerate(b):
        c = c * comb(Dg, i)
        if c == 0: continue
        fac = [num(c)]
        if i: fac.append("x" if i == 1 else f"x ^ {i}")
        if Dg - i: fac.append("y" if Dg - i == 1 else f"y ^ {Dg - i}")
        terms.append(" * ".join(fac))
    if not terms: return "0"
    lines = [" + ".join(terms[i:i + per_line]) for i in range(0, len(terms), per_line)]
    return "\n        + ".join(lines)

# ---------- the pieces ----------
D = Fr
class Piece:
    pass

def class2(idx, a, b):
    P = Piece(); P.name = f"II{idx}"; P.cls = 2
    P.a, P.b = D(a), D(b); mid = (P.a + P.b) / 2; P.sc = P.b - P.a
    s = [P.a, P.sc]
    if mid < D('0.36'):   w, wt, P.wlem = const(D('0.4126')), "0.4126", "w_eq1 (s := s) (by linarith [hs.2])"
    elif mid < D('0.5'):  w, wt, P.wlem = psub(const(D('0.4126')), psc(D('0.345'), psub(s, const(D('0.36'))))), "(0.4126 - 0.345 * (s - 0.36))", "w_eq2 (s := s) (by linarith [hs.1]) (by linarith [hs.2])"
    elif mid < D('0.67'): w, wt, P.wlem = psub(const(D('0.2961')), psc(D('0.198'), psub(s, const(D('0.5'))))), "(0.2961 - 0.198 * (s - 0.5))", "w_eq3 (s := s) (by linarith [hs.1]) (by linarith [hs.2])"
    elif mid < D('0.705'):w, wt, P.wlem = psub(const(D('0.2594')), psc(D('1.314'), psub(s, const(D('0.67'))))), "(0.2594 - 1.314 * (s - 0.67))", "w_eq4 (s := s) (by linarith [hs.1]) (by linarith [hs.2])"
    else:                 w, wt, P.wlem = const(D('0.21')), "0.21", "w_eq5 (s := s) (by linarith [hs.1])"
    if D('0.67') <= mid <= D('0.76'):
        wI, wIt, P.wIlem = psc(D('0.7128'), psub(const(D('3.04')), psc(4, s))), "0.7128 * (3.04 - 4 * s)", "wI_in (s := s) (by linarith [hs.1]) (by linarith [hs.2])"
    elif mid < D('0.67'): wI, wIt, P.wIlem = const(0), "0", "wI_lt (s := s) (by linarith [hs.2])"
    else:                 wI, wIt, P.wIlem = const(0), "0", "wI_gt (s := s) (by linarith [hs.1])"
    if mid < D('0.5'):    p, pt, v, vt, P.plem, P.vlem = const(0), "0", s, "s", "pII_lt (s := s) (by linarith [hs.2])", "vII_eq1 (s := s) (by linarith [hs.2])"
    elif mid < D('0.72'): p, pt, v, vt, P.plem, P.vlem = const(0), "0", const(D('0.5')), "0.5", "pII_lt (s := s) (by linarith [hs.2])", "vII_eq2 (s := s) (by linarith [hs.1]) (by linarith [hs.2])"
    else:
        p, pt = psub(psc(D('1.6'), s), const(D('0.66'))), "(1.6 * s - 0.66)"
        v, vt = psub(s, const(D('0.05'))), "(s - 0.05)"
        P.plem, P.vlem = "pII_ge (s := s) (by linarith [hs.1])", "vII_eq3 (s := s) (by linarith [hs.1])"
    P.u, P.p, P.v, P.s, P.dn = const(0), p, v, s, psub(w, wI)
    P.ut, P.pt, P.vt, P.st = "0", pt, vt, "s"
    P.dnt = f"({wt} - {wIt})"
    P.var = "s"
    return P

def class1():
    P = Piece(); P.name = "I"; P.cls = 1
    P.a, P.b = D(0), D('0.36'); P.sc = P.b - P.a
    u = [P.a, P.sc]
    P.u, P.p = u, u
    P.v = padd(const(D('0.51')), psc(Fr(1, 2), u)); P.s = padd(const(D('0.67')), psc(Fr(1, 4), u))
    P.dn = psc(D('0.1782'), psub(const(D('0.36')), u))
    P.ut, P.pt, P.vt, P.st = "u", "u", "(0.51 + u / 2)", "(0.67 + u / 4)"
    P.dnt = "(0.1782 * (0.36 - u))"
    P.var = "u"
    return P

def analyse(P):
    one = const(1)
    P.nu = psub(one, psub(P.s, P.v))
    P.piw = pmul(padd(psub(one, P.s), psub(P.p, P.u)), P.nu)
    P.pib = padd(psub(one, P.s), pmul(psub(P.p, P.u), P.nu))
    P.pia = psub(one, pmul(padd(psub(one, P.s), P.p), P.nu))
    dn = psc(P.sc, P.dn)
    # coefficients of the four exponentials in  SC * dn * (G - piB), order: u, p, v, s
    P.A = dict(u=pmul(dn, psub(P.u, one)), p=dn, v=psc(2, dn),
               s=pmul(dn, psub(psub(P.pia, P.piw), padd(one, P.nu))))
    P.tau = dict(u=P.u, p=P.p, v=P.v, s=P.s)
    P.Abar = {}
    for k, A in P.A.items():
        A = trim(A); dg = len(A) - 1
        P.Abar[k] = max(abs(c) for c in to_bern(A, dg))
    return P

def numerator(P, kind, sign):
    dn = psc(P.sc, P.dn)
    if kind == 'M': return dn
    if kind == 'B': return pmul(dn, P.pib)
    N = [Fr(0)]
    for k in 'upvs':
        N = padd(N, pmul(P.A[k], taylor(P.tau[k])))
    return padd(N, const(sign * sum(P.Abar.values()) * RHO))

def solve(P, kind, sign, d, margin=1e-10, den=10**12):
    """sign=+1: Q with Q*piw - N+ >= 0; sign=-1: N- - Q*piw >= 0 (Bernstein coefficients)."""
    N = trim(numerator(P, kind, sign)); piw = trim(P.piw)
    Dg = max(d + len(piw) - 1, len(N) - 1)
    bN = np.array([float(c) for c in to_bern(N, Dg)])
    A = np.array([[float(c) for c in to_bern(pmul([Fr(0)] * k + [Fr(1)], piw), Dg)] for k in range(d + 1)]).T
    obj = np.array([1.0 / (k + 1) for k in range(d + 1)])
    res = linprog(sign * obj, A_ub=-sign * A, b_ub=-sign * bN - margin, bounds=[(None, None)] * (d + 1), method='highs')
    if res.status != 0: return None
    q = [Fr(int(round(c * den)), den) for c in res.x]
    E = psub(pmul(q, piw), N) if sign > 0 else psub(N, pmul(q, piw))
    if min(to_bern(E, Dg)) < 0: return None
    return dict(q=q, E=E, Dg=Dg, integral=sum(c / (k + 1) for k, c in enumerate(q)))

def best(P, kind, sign, tol):
    """smallest degree whose certified bound is within tol of the best one found"""
    sols = {}
    for d in range(4, 15):
        r = solve(P, kind, sign, d)
        if r is not None: sols[d] = r
    assert sols, (P.name, kind, sign)
    opt = min(sign * float(r['integral']) for r in sols.values())
    for d in sorted(sols):
        if sign * float(sols[d]['integral']) - opt <= tol:
            return d, sols[d]

# ---------- Lean generation ----------
def scalar_lemma(P, kind, sign, sol):
    side = "hi" if sign > 0 else "lo"
    nm = f"sc_{P.name}_{kind}_{side}"
    q = sol['q']; Dg = sol['Dg']
    ql = "[" + ", ".join(decs(c) for c in q) + "]"
    U, Pp, V, S = (P.ut, P.pt, P.vt, P.st) if P.cls == 1 else ("0", "p", "v", "s")
    sc = decs(P.sc)
    if P.cls == 2:
        binders = "{x s p v dn : ℝ}"
        defs = (f"(hs : s = {decs(P.a)} + {sc} * x) (hp : p = {P.pt}) (hv : v = {P.vt})\n    (hdn : dn = {P.dnt})")
        subst = "subst hdn hp hv hs"
    else:
        binders = "{x u v s dn : ℝ}"
        U, Pp, V, S = "u", "u", "v", "s"
        defs = (f"(hu : u = {decs(P.a)} + {sc} * x) (hv : v = 0.51 + u / 2) (hs : s = 0.67 + u / 4)\n    (hdn : dn = 0.1782 * (0.36 - u))")
        subst = "subst hdn hv hs hu"
    piw = f"piW {U} {Pp} {V} {S}"
    out = []
    if kind in ('M', 'B'):
        F = f"{sc} * dn * 1" if kind == 'M' else f"{sc} * dn * piB {U} {Pp} {V} {S}"
        stmt = f"{F} ≤ polyL {ql} x * {piw}" if sign > 0 else f"polyL {ql} x * {piw} ≤ {F}"
        diff = f"polyL {ql} x * {piw} - {F}" if sign > 0 else f"{F} - polyL {ql} x * {piw}"
        out.append(f"lemma {nm} {binders} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)\n    {defs} :\n    {stmt} := by")
        out.append("  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 - x := ⟨_, rfl⟩")
        out.append("  have hy0 : 0 ≤ y := by linarith")
        out.append(f"  have key : {diff}\n      = {bern_sum(sol['E'], Dg)} := by")
        simpset = "polyL, piW, nu" if kind == 'M' else "polyL, piW, piB, nu"
        out.append(f"    {subst} hy\n    simp only [{simpset}]\n    ring")
        out.append(f"  have hpos : 0 ≤ {diff} := by\n    rw [key]\n    positivity")
        out.append("  linarith\n")
        return nm, "\n".join(out)
    # kind X
    Atext = dict(u=f"{sc} * dn * ({U} - 1)", p=f"{sc} * dn", v=f"{sc} * dn * 2",
                 s=f"{sc} * dn * (piA {U} {Pp} {V} {S} - {piw} - (1 + nu {V} {S}))")
    tau = dict(u=U, p=Pp, v=V, s=S)
    F = (f"{sc} * dn * ({U} * Eu + (Ep - Eu) + (piA {U} {Pp} {V} {S} - {piw}) * Es\n"
         f"        - ((1 + nu {V} {S}) * Es - 2 * Ev))")
    hyps = " ".join(f"(hE{k} : |E{k} - expT ({tau[k]} - 1)| ≤ rho)" for k in 'upvs')
    stmt = f"{F}\n      ≤ polyL {ql} x * {piw}" if sign > 0 else f"polyL {ql} x * {piw}\n      ≤ {F}"
    out.append(f"lemma {nm} {binders[:-5]} Eu Ep Ev Es : ℝ}} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)\n    {defs}\n    {hyps} :\n    {stmt} := by")
    out.append("  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 - x := ⟨_, rfl⟩")
    out.append("  have hy0 : 0 ≤ y := by linarith")
    # abs bounds
    for k in 'upvs':
        A = trim(P.A[k]); dg = max(len(A) - 1, 1); Ab = P.Abar[k]
        up = psub(const(Ab), A); lo = padd(const(Ab), A)
        out.append(f"  have hA{k} : |{Atext[k]}| ≤ {num(Ab)} := by")
        unf = "\n      simp only [piA, piW, nu]" if k == 's' else ""
        out.append(f"    have h1 : {num(Ab)} - {Atext[k]}\n        = {bern_sum(up, dg)} := by\n      {subst} hy{unf}\n      ring")
        out.append(f"    have h2 : {num(Ab)} + {Atext[k]}\n        = {bern_sum(lo, dg)} := by\n      {subst} hy{unf}\n      ring")
        pos1 = "" if bern_sum(up, dg) == "0" else "\n      positivity"
        pos2 = "" if bern_sum(lo, dg) == "0" else "\n      positivity"
        out.append(f"    have h1' : 0 ≤ {num(Ab)} - {Atext[k]} := by\n      rw [h1]{pos1}")
        out.append(f"    have h2' : 0 ≤ {num(Ab)} + {Atext[k]} := by\n      rw [h2]{pos2}")
        out.append("    rw [abs_le]\n    constructor <;> linarith")
        lem = "mul_le_of_abs_sub_le" if sign > 0 else "mul_ge_of_abs_sub_le"
        out.append(f"  have hB{k} := {lem} hA{k} hE{k}")
    tsum = " + ".join(f"{Atext[k]} * expT ({tau[k]} - 1)" for k in 'upvs')
    absum = num(sum(P.Abar.values()))
    if sign > 0:
        diff = f"polyL {ql} x * {piw}\n      - ({tsum}\n        + {absum} * rho)"
    else:
        diff = f"({tsum}\n        - {absum} * rho)\n      - polyL {ql} x * {piw}"
    out.append(f"  have key : {diff}\n      = {bern_sum(sol['E'], Dg)} := by")
    out.append(f"    {subst} hy\n    simp only [polyL, piA, piW, nu, expT, rho]\n    ring")
    out.append(f"  have hpos : 0 ≤ {diff} := by\n    rw [key]\n    positivity")
    out.append(f"  have hF : {F}\n      = {' + '.join(f'{Atext[k]} * E{k}' for k in 'upvs')} := by\n    ring")
    out.append("  rw [hF]")
    out.append("  linarith\n")
    return nm, "\n".join(out)


def outward(v, sign, digits=13):
    """round the exact value outward (up if sign > 0, down otherwise) to a decimal"""
    sc = 10 ** digits
    n = v * sc
    f = n.numerator // n.denominator
    if sign > 0 and Fr(f) != n: f += 1
    return Fr(f, sc)

def encl_theorem(P, kind, sols):
    """the enclosure of the integral of kind `kind` over the piece P"""
    lo, hi = sols[-1], sols[+1]
    var = P.var
    a, b, sc = decs(P.a), decs(P.b), decs(P.sc)
    if P.cls == 2:
        U, PE, VE, S, DN = "0", P.pt, P.vt, "s", P.dnt
        orig = dict(M="1", B="piB 0 (pII s) (vII s) s",
                    X="(G 0 (pII s) (vII s) s - piB 0 (pII s) (vII s) s)")[kind] + " * rhoII s"
        taus = [("p", PE), ("v", VE), ("s", "s")]
    else:
        U, PE, VE, S, DN = "u", "u", P.vt, P.st, P.dnt
        orig = dict(M="1", B="piB u u (vI u) (sI u)",
                    X="(G u u (vI u) (sI u) - piB u u (vI u) (sI u))")[kind] + " * rhoI u"
        taus = [("u", "u"), ("v", VE), ("s", S)]
    args = f"{U} {PE} {VE} {S}"
    Fexp = dict(M="1", B=f"piB {args}", X=f"(G {args} - piB {args})")[kind]
    fp = f"fun {var} : ℝ => {Fexp} * ({DN} / piW {args})"
    LO = "[" + ", ".join(decs(c) for c in lo['q']) + "]"
    HI = "[" + ", ".join(decs(c) for c in hi['q']) + "]"
    lo_d, hi_d = outward(lo['integral'], -1), outward(hi['integral'], +1)
    nm = f"encl_{P.name}_{kind}"
    o = []
    o.append(f"/-- The integral of kind `{kind}` over the piece `{P.name}`. -/")
    o.append(f"theorem {nm} :\n    Encl (fun {var} => {orig}) {a} {b}\n      {decp(lo_d)} {decp(hi_d)} := by")
    o.append(f"  have hπ : ∀ {var} : ℝ, {a} ≤ {var} → {var} ≤ {b} → 0 < piW {args} := by")
    o.append(f"    intro {var} h1 h2\n    unfold piW nu\n    apply mul_pos <;> linarith")
    o.append(f"  have hrange : ∀ x {var} : ℝ, 0 ≤ x → x ≤ 1 → {var} = {a} + {sc} * x → {a} ≤ {var} ∧ {var} ≤ {b} := by")
    o.append(f"    intro x {var} hx0 hx1 h\n    constructor <;> linarith")
    if kind == 'X':
        conj = " ∧ ".join(f"(0 ≤ ({t} : ℝ) ∧ ({t} : ℝ) ≤ 1)" for _, t in taus)
        o.append(f"  have hτ : ∀ {var} : ℝ, {a} ≤ {var} → {var} ≤ {b} →\n      {conj} := by")
        o.append(f"    intro {var} h1 h2\n    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith")
    o.append(f"  refine Encl.mono (lo := polyIntL {LO} 0)\n    (hi := polyIntL {HI} 0) ?_\n    (by norm_num [polyIntL]) (by norm_num [polyIntL])")
    o.append(f"  refine encl_of_poly (fp := {fp})\n    (sc := {sc}) (by norm_num) (by norm_num) _ _ ?_ ?_ ?_ ?_")
    # the integrand on the open piece
    if P.cls == 2:
        o.append(f"  · intro s hs\n    rw [rhoII, {P.plem}, {P.vlem},\n      {P.wlem}, {P.wIlem}]")
    else:
        o.append("  · intro u _\n    rfl")
    # continuity
    o.append(f"  · exact continuousOn_mul_div (F := fun {var} : ℝ => {Fexp})\n"
             f"      (dn := fun {var} : ℝ => {DN})\n"
             f"      (π := fun {var} : ℝ => piW {args})\n"
             f"      (by fun_prop) (by fun_prop) (by fun_prop) (fun {var} h{var} => hπ {var} h{var}.1 h{var}.2)")
    # the two polynomial bounds
    for side, wrap in (("lo", "lo_of_mul"), ("hi", "hi_of_mul")):
        o.append(f"  · intro x {var} hx0 hx1 h")
        o.append(f"    obtain ⟨h1, h2⟩ := hrange x {var} hx0 hx1 h")
        sc_args = "hx0 hx1 h rfl rfl rfl"
        if kind == 'X':
            o.append(f"    obtain ⟨ha, hb, hc⟩ := hτ {var} h1 h2")
            o.append("    rw [G_sub_piB]")
            if P.cls == 2:
                tay = "(g_taylor (τ := 0) le_rfl zero_le_one) (g_taylor ha.1 ha.2)\n        (g_taylor hb.1 hb.2) (g_taylor hc.1 hc.2)"
            else:
                tay = "(g_taylor ha.1 ha.2) (g_taylor ha.1 ha.2)\n        (g_taylor hb.1 hb.2) (g_taylor hc.1 hc.2)"
            sc_args += "\n        " + tay
        o.append(f"    exact {wrap} (hπ {var} h1 h2)\n      (sc_{P.name}_{kind}_{side} {sc_args})")
    o.append("")
    return nm, lo_d, hi_d, "\n".join(o)

HEADER = '''import RandomOrderCert.Profile.Tools

/-!
# Polynomial enclosures of the integrands of Appendix D.4: piece %s

Generated by `scripts/gen_profile.py`.  On a piece `[a, b]` of the label (or of the time `u`
for class I), with `x = (s - a) / (b - a) ∈ [0, 1]`, each lemma states that a polynomial
`polyL cs x` bounds `(b - a) · (numerator of the integrand)` after multiplication by `π_w`.
The exponentials are replaced by their Taylor polynomial `expT` with the error `rho`; the
remaining polynomial inequality is certified by a Bernstein form (`y = 1 - x`).
-/

set_option maxHeartbeats 4000000

namespace Profile

'''


SUMHEADER = '''import RandomOrderCert.Profile.Pieces.I
import RandomOrderCert.Profile.Pieces.II1
import RandomOrderCert.Profile.Pieces.II2
import RandomOrderCert.Profile.Pieces.II3
import RandomOrderCert.Profile.Pieces.II4
import RandomOrderCert.Profile.Pieces.II5
import RandomOrderCert.Profile.Pieces.II6
import RandomOrderCert.Profile.Pieces.II7

/-!
# Enclosures of the three integrals over `μ*`

Generated by `scripts/gen_profile.py`.  The enclosures of the pieces are added up; the results
are `encl_M`, `encl_B` and `encl_X`.
-/

namespace Profile
'''

if __name__ == "__main__":
    import os
    default = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "RandomOrderCert", "Profile")
    outdir = sys.argv[1] if len(sys.argv) > 1 else default
    os.makedirs(os.path.join(outdir, "Pieces"), exist_ok=True)
    brk = ['0', '0.36', '0.5', '0.67', '0.705', '0.72', '0.76', '0.95']
    pieces = [analyse(class1())] + [analyse(class2(i + 1, a, b)) for i, (a, b) in enumerate(zip(brk[:-1], brk[1:]))]
    bounds = {}
    for P in pieces:
        out = [HEADER % P.name]
        for kind in ['M', 'B', 'X']:
            sols = {}
            for sign in (+1, -1):
                d, sol = best(P, kind, sign, 3e-10)
                sols[sign] = sol
                nm, txt = scalar_lemma(P, kind, sign, sol)
                out.append(txt)
            nm, lo_d, hi_d, txt = encl_theorem(P, kind, sols)
            bounds[(P.name, kind)] = (lo_d, hi_d)
            out.append(txt)
        out.append("end Profile\n")
        open(os.path.join(outdir, "Pieces", f"{P.name}.lean"), "w").write("\n".join(out))
    # ---- Sum.lean
    o = [SUMHEADER]
    names2 = [P.name for P in pieces if P.cls == 2]
    orig2 = dict(M="1 * rhoII s", B="piB 0 (pII s) (vII s) s * rhoII s",
                 X="(G 0 (pII s) (vII s) s - piB 0 (pII s) (vII s) s) * rhoII s")
    orig1 = dict(M="1 * rhoI u", B="piB u u (vI u) (sI u) * rhoI u",
                 X="(G u u (vI u) (sI u) - piB u u (vI u) (sI u)) * rhoI u")
    quantity = dict(M="M", B="B", X="(integ fun u p v s => G u p v s - piB u p v s)")
    for kind in ['M', 'B', 'X']:
        lo2 = sum(bounds[(n, kind)][0] for n in names2); hi2 = sum(bounds[(n, kind)][1] for n in names2)
        chain = f"encl_{names2[0]}_{kind}"
        for n in names2[1:]:
            chain = f"({chain}.add encl_{n}_{kind})"
        o.append(f"/-- Class II, kind `{kind}`: the seven pieces of `[0, 0.95]` together. -/")
        o.append(f"theorem encl_II_{kind} :\n    Encl (fun s => {orig2[kind]}) 0 0.95\n      {decp(lo2)} {decp(hi2)} :=\n  {chain}.mono\n    (by norm_num) (by norm_num)\n")
        lo = lo2 + bounds[("I", kind)][0]; hi = hi2 + bounds[("I", kind)][1]
        o.append(f"/-- The enclosure of `{quantity[kind]}`. -/")
        o.append(f"theorem encl_{kind} :\n    {decs(lo)} ≤ {quantity[kind]} ∧\n      {quantity[kind]} ≤ {decs(hi)} := by")
        o.append(f"  have e : {quantity[kind]}\n      = (∫ u in (0 : ℝ)..0.36, {orig1[kind]})\n        + ∫ s in (0 : ℝ)..0.95, {orig2[kind]} := rfl")
        o.append(f"  have h1 := encl_I_{kind}\n  have h2 := encl_II_{kind}\n  rw [e]\n  constructor <;> linarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2]\n")
        print(kind, f"enclosure [{float(lo):.13f}, {float(hi):.13f}] width {float(hi - lo):.2e}")
    o.append("end Profile\n")
    open(os.path.join(outdir, "Sum.lean"), "w").write("\n".join(o))
