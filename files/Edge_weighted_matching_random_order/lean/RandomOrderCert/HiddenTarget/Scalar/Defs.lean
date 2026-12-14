import Mathlib

/-!
# The real functions of Section 5 and Appendix B

These are the auxiliary functions used in the proof of the hidden-target lemma:
the comparison function `ψ_v`, its derivative, `χ_v`, the Young pair `(α_v, β_v)`,
and the scalar quantity `R_k(q, r)`.

None of these definitions occurs in the statement of the certified theorem.  They are
proof devices, so nothing here has to be trusted: in particular `dpsi` is *defined* by
the formula (B.1) for the derivative of `psi`, and the proof only uses inequalities
between these explicit functions (it never differentiates).
-/

namespace HiddenTarget
namespace Scalar

noncomputable section

/-- The constant `κ = 3/4`. -/
def kap : ℝ := 3 / 4

/-- `λ_v = v (1 - v)`. -/
def lam (v : ℝ) : ℝ := v * (1 - v)

/-- The denominator `D_v(r)` of the comparison function, eq. (5.7). -/
def Dv (v r : ℝ) : ℝ :=
  if r ≤ 1 then 2 / 3 + 2 * v else 2 + 4 / 3 * v + (3 / 2 - 13 / 14 * v) * (r - 1)

/-- The comparison function `ψ_v(r) = (r - 1)² / D_v(r)`, eq. (5.7). -/
def psi (v r : ℝ) : ℝ := (r - 1) ^ 2 / Dv v r

/-- The formula (B.1) for the derivative of `ψ_v`: `ω (2 - U ω)` with `ω = (r - 1) / D_v(r)`. -/
def dpsi (v r : ℝ) : ℝ :=
  if r ≤ 1 then 2 * (r - 1) / (2 / 3 + 2 * v)
  else (r - 1) / Dv v r * (2 - (3 / 2 - 13 / 14 * v) * ((r - 1) / Dv v r))

/-- `χ_v(r) = ψ_v(r) - r ψ_v'(r)`. -/
def chi (v r : ℝ) : ℝ := psi v r - r * dpsi v r

/-- `α_v(u) = (1 - b) u² / (1 - b u)` with `b = v / (κ + v)` for `u < 0` and `b = 1/3`
for `u ≥ 0`, eq. (5.9). -/
def alpha (v u : ℝ) : ℝ :=
  if u < 0 then kap * u ^ 2 / (kap + v - v * u) else 2 * u ^ 2 / (3 - u)

/-- `β_v(g)`, eq. (5.9). -/
def beta (v g : ℝ) : ℝ :=
  if g < 0 then (kap + v) * g ^ 2 / (Real.sqrt kap + Real.sqrt (kap + v * g)) ^ 2
  else 3 / 8 * g ^ 2

/-- `Δ_k(r) = (λ_t ψ_t(r) - λ_s ψ_s(r)) / (t - s)`. -/
def Delta (t s r : ℝ) : ℝ := (lam t * psi t r - lam s * psi s r) / (t - s)

/-- `C_k(r, L)`, eq. (5.12). -/
def Ck (t s r L : ℝ) : ℝ :=
  Delta t s r + (1 - s) * chi s r * (L - 1 + r) + r * s * (1 - s) * beta s (dpsi s r)

/-- The scalar quantity `R_k(q, r)`, eq. (5.14), with `u = 1 - q r / t`. -/
def Rk (t s q r : ℝ) : ℝ :=
  (t - q) * t * (1 - q * r / t) - t ^ 2 * (1 - q) * alpha t (1 - q * r / t)
    - q * Ck t s r (t * (1 - q * r / t))

end

end Scalar
end HiddenTarget
