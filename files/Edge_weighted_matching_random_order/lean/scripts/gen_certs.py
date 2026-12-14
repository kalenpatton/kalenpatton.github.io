"""Generate RandomOrderCert/HiddenTarget/Scalar/Certificates.lean.

Usage:  python3 gen_certs.py [output file]

Each polynomial inequality of Appendix B is certified by a Bernstein form with nonnegative
rational coefficients on a triangle (or on a few triangles that cover the region).  The script
computes the forms in exact rational arithmetic and writes them as Lean lemmas; Lean then
checks every identity with `ring` and every sign with `positivity`, so nothing in this script
has to be trusted.
"""
import os, sys
from fractions import Fraction as Fr
from cert import *
F = Fr

def V(s): return F(2,3)+2*s
def Lam(s): return F(5,3)+s
def W(s): return 2+F(4,3)*s
def U(s): return F(3,2)-F(13,14)*s

# ---- polynomials in (s, t): python function and Lean body ----
polys = {}
def pS(s,t):
    return F(4,3)*(1+2*t)*17*V(s)*(F(2,3)+s/2) - 7*Lam(s)**2*V(t)*(F(2,3)+s/2) - 17*V(s)*(1-s)*t
polys["pS"] = (pS, "4 / 3 * (1 + 2 * t) * 17 * (2 / 3 + 2 * s) * (2 / 3 + s / 2)\n    - 7 * (5 / 3 + s) ^ 2 * (2 / 3 + 2 * t) * (2 / 3 + s / 2) - 17 * (2 / 3 + 2 * s) * (1 - s) * t",
   "The inequality `(V + c)² / A + c t / (2/3 + s/2) ≤ (4/3)(1 + 2t)` of the sufficient condition,\nmultiplied by `17 V (2/3 + s/2)`.")
def pB0a1(s,t): return 51 + (Lam(s) - 4*t*V(s))*(14+42*t)
polys["pB0a1"] = (pB0a1, "51 + (5 / 3 + s - 4 * t * (2 / 3 + 2 * s)) * (14 + 42 * t)",
   "`-P'(1) = a + Λ - 4 t V ≥ 0` at the boundary `r = 0`, multiplied by `14 + 42 t`.")
def pB0a2(s,t): return 51 + (t*V(s) - Lam(s))*(14+42*t)
polys["pB0a2"] = (pB0a2, "51 + (t * (2 / 3 + 2 * s) - (5 / 3 + s)) * (14 + 42 * t)",
   "`P(1) / 2 = a - Λ + t V ≥ 0` at the boundary `r = 0`, multiplied by `14 + 42 t`.")
def pB0b(s,t): return 24*51*t*V(s)*(14+42*t) - (3*Lam(s)*(14+42*t) - 51)**2
polys["pB0b"] = (pB0b, "24 * 51 * t * (2 / 3 + 2 * s) * (14 + 42 * t) - (3 * (5 / 3 + s) * (14 + 42 * t) - 51) ^ 2",
   "Minus the discriminant of `P` at the boundary `r = 0`, multiplied by `(14 + 42 t)²`.")
def pB1(s,t): return (4*t+2)*(1-s)*(F(2,3)+s/2) - t*(F(8,3) - t*V(s))**2
polys["pB1"] = (pB1, "(4 * t + 2) * (1 - s) * (2 / 3 + s / 2) - t * (8 / 3 - t * (2 / 3 + 2 * s)) ^ 2",
   "The quantity `t · G` at the boundary `u = 1`.")
def pA0(s,t):
    C = W(s)+2*(1-s); m = F(3,8)*s*(1-s)
    return t*F(10,3)*W(s) + W(t)*((1-s)*W(s) - (F(3,4)+t)*C**2/7 - 4*m - F(1,6))
polys["pA0"] = (pA0, "t * (10 / 3) * (2 + 4 / 3 * s)\n    + (2 + 4 / 3 * t) * ((1 - s) * (2 + 4 / 3 * s) - (3 / 4 + t) * (2 + 4 / 3 * s + 2 * (1 - s)) ^ 2 / 7\n        - 4 * (3 / 8 * s * (1 - s)) - 1 / 6)",
   "`W_t (A₀ - Q₀)`: the intercept on the upper side.")
def pA1(s,t):
    m = F(3,8)*s*(1-s)
    return t*F(4,7)*U(s) + U(t)*((1-s)*W(s) - (F(3,4)+t)*U(s)**2 - m - s**2*(1-s)/3)
polys["pA1"] = (pA1, "t * (4 / 7) * (3 / 2 - 13 / 14 * s)\n    + (3 / 2 - 13 / 14 * t) * ((1 - s) * (2 + 4 / 3 * s) - (3 / 4 + t) * (3 / 2 - 13 / 14 * s) ^ 2\n        - 3 / 8 * s * (1 - s) - s ^ 2 * (1 - s) / 3)",
   "`U_t (A₁ - Q₁)`: the slope on the upper side.")

h = F(1,2)
T   = [(0,0),(1,h),(1,1)]
Th  = [(0,0),(h,F(1,4)),(h,h)]
T1  = [(h,F(1,4)),(h,h),(1,h)]
T2  = [(h,h),(1,h),(1,1)]
Tm  = [(h,F(1,4)),(h,h),(1,1)]
Tr  = [(h,F(1,4)),(1,h),(1,1)]
third = F(1,3)
TSa = [(0,0),(third,third/2),(1,1)]
TSb = [(third,third/2),(1,h),(1,1)]
TAa = [(0,0),(h,F(1,4)),(1,1)]

# name -> list of (suffix, triangle)
jobs = [("pS",[("a",TSa),("b",TSb)]), ("pB0a1",[("",Th)]), ("pB0a2",[("",Th)]),
        ("pB0b",[("a",T1),("b",T2)]), ("pB1",[("a",Th),("b",Tm),("c",Tr)]),
        ("pA0",[("",T)]), ("pA1",[("a",TAa),("b",Tr)])]

def aff(c0, cb, cc):
    """Lean text of c0 + cb*b + cc*c."""
    parts = []
    if c0 != 0: parts.append(lean_num(c0))
    for coef, nm in ((cb,"b"),(cc,"c")):
        if coef == 0: continue
        if coef == 1: parts.append(nm)
        else: parts.append(f"{lean_num(coef)} * {nm}" if Fr(coef).denominator == 1 else f"({lean_num(coef)}) * {nm}")
    return " + ".join(parts) if parts else "0"

def aff_st(c0, ct, cs):
    """Lean text of c0 + ct*t + cs*s."""
    parts = []
    for coef, nm in ((c0, ""), (ct, "t"), (cs, "s")):
        coef = Fr(coef)
        if coef == 0:
            continue
        mag = abs(coef)
        if nm == "":
            txt = lean_num(mag)
        elif mag == 1:
            txt = nm
        else:
            txt = f"{lean_num(mag)} * {nm}"
        if not parts:
            parts.append(txt if coef > 0 else f"-{txt}" if mag.denominator == 1 or nm == "" else f"-({lean_num(mag)}) * {nm}")
        else:
            parts.append(("+ " if coef > 0 else "- ") + txt)
    return " ".join(parts) if parts else "0"

out = []
NABC = ["a'", 'b', 'c']
NABX = ["a'", 'b', 'x']
out.append('''import Mathlib

/-!
# Positivity certificates for polynomial inequalities in `(s, t)`

Appendix B needs several polynomial inequalities on the triangle `t / 2 ≤ s ≤ t ≤ 1`
(or on a part of it).  The paper proves them by monotonicity and concavity arguments.
Here each of them is certified directly: on a triangle with barycentric coordinates
`a, b, c ≥ 0`, `a + b + c = 1`, the polynomial is written as a combination of the monomials
`a ^ i * b ^ j * c ^ k` with nonnegative rational coefficients (its Bernstein form).
Lean checks the identity with `ring` and the sign with `positivity`.

The statements and proofs in this file were generated by the script
`scripts/gen_certs.py` (exact rational arithmetic); nothing here has to be trusted,
since Lean checks every identity.
-/

namespace HiddenTarget
namespace Scalar
namespace Cert
''')
for name,(f,body,doc) in polys.items():
    out.append(f"/-- {doc} -/\nnoncomputable def {name} (s t : ℝ) : ℝ :=\n  {body}\n")

for name, tris in jobs:
    f = polys[name][0]
    for suf, tri in tris:
        (t0,t1,t2),(s0,s1,s2),ls = triangle_bary(tri)
        a,b,c = (P.var(i,3) for i in range(3))
        t = t0*a + t1*b + t2*c
        s = s0*a + s1*b + s2*c
        q = certify(f(s,t), [[0,1,2]], max_elev=12, verbose=False)
        assert q is not None, (name, suf)
        deg = sum(next(iter(q.d)))
        s_bc = aff(s0, s1-s0, s2-s0)
        t_bc = aff(t0, t1-t0, t2-t0)
        ln = f"{name}_cert{('_'+suf) if suf else ''}"
        verts = ", ".join(f"({lean_num(tt)}, {lean_num(ss)})" for tt,ss in tri)
        out.append(f"/-- Bernstein form of degree {deg} on the triangle with vertices `(t, s)` = {verts}. -/")
        out.append(f"lemma {ln} {{a b c : ℝ}} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :\n    0 ≤ {name} ({s_bc}) ({t_bc}) := by")
        out.append(f"  have key : ∀ a' : ℝ, a' = 1 - b - c → {name} ({s_bc}) ({t_bc})\n      = {lean_sum(q, NABC)} := by\n    intro a' h'\n    subst h'\n    unfold {name}\n    ring")
        out.append("  rw [key a (by linarith)]\n  positivity\n")
        # wrapper in (s, t)
        l0,l1,l2 = ls
        L = [aff_st(*l) for l in (l0,l1,l2)]
        out.append(f"lemma {name}_tri{('_'+suf) if suf else ''} {{s t : ℝ}} (h0 : 0 ≤ {L[0]}) (h1 : 0 ≤ {L[1]})\n    (h2 : 0 ≤ {L[2]}) : 0 ≤ {name} s t := by")
        out.append(f"  have := {ln} h0 h1 h2 (by ring)\n  convert this using 2 <;> ring\n")

# ---- polynomials in (s, x), s in [lo, hi], x >= 0 ----
def Pi_of(s, x):
    Wv = 2+F(4,3)*s; Uv = F(3,2)-F(13,14)*s; Vv = Wv-Uv; D = Wv+Uv*x; C = Wv+2*(1-s)
    return (C**2/7 + Uv**2*x)*(D**2*(7+x) + x*D*(Wv-4*(1-s)) - (1-s)*Vv*x**2) - (D**2 + (1-s)*(2*D+Vv*x))**2
Pi_body = """((2 + 4 / 3 * s + 2 * (1 - s)) ^ 2 / 7 + (3 / 2 - 13 / 14 * s) ^ 2 * x)
      * ((2 + 4 / 3 * s + (3 / 2 - 13 / 14 * s) * x) ^ 2 * (7 + x)
          + x * (2 + 4 / 3 * s + (3 / 2 - 13 / 14 * s) * x) * (2 + 4 / 3 * s - 4 * (1 - s))
          - (1 - s) * (1 / 2 + 95 / 42 * s) * x ^ 2)
    - ((2 + 4 / 3 * s + (3 / 2 - 13 / 14 * s) * x) ^ 2
        + (1 - s) * (2 * (2 + 4 / 3 * s + (3 / 2 - 13 / 14 * s) * x) + (1 / 2 + 95 / 42 * s) * x)) ^ 2"""
out.append(f"/-- `D² ((C²/7 + U² x) N - (D + (1 - s) K)²)`: the key affine estimate (B.6) on the upper side. -/\nnoncomputable def pJ (s x : ℝ) : ℝ :=\n  {Pi_body}\n")
for suf,(lo,hi) in [("a",(F(0),h)),("b",(h,F(1)))]:
    a,b,x = (P.var(i,3) for i in range(3))
    s = lo*a + hi*b
    q = certify(Pi_of(s,x), [[0,1]], max_elev=10, verbose=False)
    assert q is not None
    s_b = aff(lo, hi-lo, 0)
    out.append(f"/-- Bernstein form in `s ∈ [{lean_num(lo)}, {lean_num(hi)}]`, coefficientwise in `x ≥ 0`. -/")
    out.append(f"lemma pJ_cert_{suf} {{a b x : ℝ}} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (h : a + b = 1) :\n    0 ≤ pJ ({s_b}) x := by")
    out.append(f"  have key : ∀ a' : ℝ, a' = 1 - b → pJ ({s_b}) x\n      = {lean_sum(q, NABX)} := by\n    intro a' h'\n    subst h'\n    unfold pJ\n    ring")
    out.append("  rw [key a (by linarith)]\n  positivity\n")
out.append('''lemma pJ_nonneg {s x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : 0 ≤ x) : 0 ≤ pJ s x := by
  rcases le_total s (1 / 2) with h | h
  · have := pJ_cert_a (a := 1 - 2 * s) (b := 2 * s) (x := x) (by linarith) (by linarith) hx (by ring)
    convert this using 2
    ring
  · have := pJ_cert_b (a := 2 - 2 * s) (b := 2 * s - 1) (x := x) (by linarith) (by linarith) hx
      (by ring)
    convert this using 2
    ring
''')
out.append('''/-! ## The inequalities on the regions where they are used -/

lemma pS_nonneg {s t : ℝ} (h1 : t ≤ 1) (h2 : s ≤ t) (h3 : t ≤ 2 * s) : 0 ≤ pS s t := by
  rcases le_total (5 * t - 1) (4 * s) with h | h
  · exact pS_tri_a (by linarith) (by linarith) (by linarith)
  · exact pS_tri_b (by linarith) (by linarith) (by linarith)

lemma pB0a1_nonneg {s t : ℝ} (h1 : t ≤ 1 / 2) (h2 : s ≤ t) (h3 : t ≤ 2 * s) : 0 ≤ pB0a1 s t :=
  pB0a1_tri (by linarith) (by linarith) (by linarith)

lemma pB0a2_nonneg {s t : ℝ} (h1 : t ≤ 1 / 2) (h2 : s ≤ t) (h3 : t ≤ 2 * s) : 0 ≤ pB0a2 s t :=
  pB0a2_tri (by linarith) (by linarith) (by linarith)

lemma pB0b_nonneg {s t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t ≤ 1) (h2 : s ≤ t) (h3 : t ≤ 2 * s) :
    0 ≤ pB0b s t := by
  rcases le_total s (1 / 2) with h | h
  · exact pB0b_tri_a (by linarith) (by linarith) (by linarith)
  · exact pB0b_tri_b (by linarith) (by linarith) (by linarith)

lemma pB1_nonneg {s t : ℝ} (h1 : t ≤ 1) (h2 : s ≤ t) (h3 : t ≤ 2 * s) : 0 ≤ pB1 s t := by
  rcases le_total t (1 / 2) with h | h
  · exact pB1_tri_a (by linarith) (by linarith) (by linarith)
  · rcases le_total (3 * t - 1) (2 * s) with h' | h'
    · exact pB1_tri_b (by linarith) (by linarith) (by linarith)
    · exact pB1_tri_c (by linarith) (by linarith) (by linarith)

lemma pA0_nonneg {s t : ℝ} (h1 : t ≤ 1) (h2 : s ≤ t) (h3 : t ≤ 2 * s) : 0 ≤ pA0 s t :=
  pA0_tri (by linarith) (by linarith) (by linarith)

lemma pA1_nonneg {s t : ℝ} (h1 : t ≤ 1) (h2 : s ≤ t) (h3 : t ≤ 2 * s) : 0 ≤ pA1 s t := by
  rcases le_total (3 * t - 1) (2 * s) with h | h
  · exact pA1_tri_a (by linarith) (by linarith) (by linarith)
  · exact pA1_tri_b (by linarith) (by linarith) (by linarith)
''')
out.append("end Cert\nend Scalar\nend HiddenTarget")
default = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "RandomOrderCert",
                       "HiddenTarget", "Scalar", "Certificates.lean")
target = sys.argv[1] if len(sys.argv) > 1 else default
open(target, "w").write("\n".join(out) + "\n")
print("wrote", os.path.normpath(target))
print(len("\n".join(out).splitlines()), "lines")
