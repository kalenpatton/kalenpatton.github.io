import Mathlib

/-!
# The explicit profile `μ*` of Appendix D.4: definitions

These definitions mirror Appendix D of the paper:

* `g`, `gam`: the weight `g(t) = e^{t-1}` of a booking at time `t`, and `γ = 1 - 1/e`;
* `nu`, `piW`, `piB`, `piA`: the probabilities (D.3) of a pair of type `θ = (u, p, v, s)`;
* `G`: the return (D.4) of a pair, with its two integrals evaluated as stated below (D.4);
* `w`, `wI`, `pII`, `vII`, `sI`, `vI`, `rhoI`, `rhoII`: the supply and the two classes of
  pairs of Section D.4, with their densities;
* `integ F`: the integral `∫ F dμ*` of a function `F` of the type;
* `M`, `B`, `x1`, `L`, `R`: the number of pairs, the number of full partners, the final
  position `x(1)` of the frontier *in the per-pair form of Lemma D.1*, the reserve term (D.10),
  and the ratio (D.11).
-/

namespace Profile

noncomputable section

/-- `g(t) = e^{t-1}`: the value at time `1` of a unit booked at time `t`. -/
def g (t : ℝ) : ℝ := Real.exp (t - 1)

/-- `γ = 1 - 1/e`. -/
def gam : ℝ := 1 - Real.exp (-1)

/-! ## One pair of type `θ = (u, p, v, s)` -/

/-- The probability `ν = 1 - (s - v)` that `z` misses its private window. -/
def nu (v s : ℝ) : ℝ := 1 - (s - v)

/-- `π_w(θ)`: the probability that the partner is filled by a supply, (D.3). -/
def piW (u p v s : ℝ) : ℝ := (1 - s + p - u) * nu v s

/-- `π_b(θ)`: the probability that the partner is full at time `1`, (D.3). -/
def piB (u p v s : ℝ) : ℝ := 1 - s + (p - u) * nu v s

/-- `π_a(θ)`: the probability that the final buyer is full when the frontier reaches it, (D.3). -/
def piA (_u p v s : ℝ) : ℝ := 1 - (1 - s + p) * nu v s

/-- The return `G(θ)` of a pair, (D.4), where `∫_u^p g = g(p) - g(u)` and
`∫_v^s (1 - t + v) g(t) dt = (1 + ν) g(s) - 2 g(v)`. -/
def G (u p v s : ℝ) : ℝ :=
  u * g u + (g p - g u) + (piA u p v s - piW u p v s) * g s
    - ((1 + nu v s) * g s - 2 * g v) + piB u p v s

/-! ## The profile `μ*` of Section D.4 -/

/-- The end `T` of the sweep. -/
def T : ℝ := 0.95

/-- The supply `w`. -/
def w (t : ℝ) : ℝ :=
  if t < 0.36 then 0.4126
  else if t < 0.5 then 0.4126 - 0.345 * (t - 0.36)
  else if t < 0.67 then 0.2961 - 0.198 * (t - 0.5)
  else if t < 0.705 then 0.2594 - 1.314 * (t - 0.67)
  else 0.21

/-- `q = w(0)`: the size of the tail. -/
def q : ℝ := 0.4126

/-- Class I: the label and the dial `v` of the pair with early-buyer time `u ∈ [0, 0.36]`;
its type is `θ_I(u) = (u, u, vI u, sI u)`. -/
def sI (u : ℝ) : ℝ := 0.67 + u / 4

/-- See `sI`. -/
def vI (u : ℝ) : ℝ := 0.51 + u / 2

/-- The density of class I per unit of `u`. -/
def rhoI (u : ℝ) : ℝ := 0.1782 * (0.36 - u) / piW u u (vI u) (sI u)

/-- The part of the supply that class I uses, as a function of the label. -/
def wI (s : ℝ) : ℝ := if 0.67 ≤ s ∧ s ≤ 0.76 then 0.7128 * (3.04 - 4 * s) else 0

/-- Class II: the dial `p` of the pair with label `s`; its type is
`θ_II(s) = (0, pII s, vII s, s)`. -/
def pII (s : ℝ) : ℝ := if s < 0.72 then 0 else 1.6 * s - 0.66

/-- See `pII`. -/
def vII (s : ℝ) : ℝ := if s < 0.5 then s else if s < 0.72 then 0.5 else s - 0.05

/-- The density of class II per unit of the label `s`: it uses the rest of the supply. -/
def rhoII (s : ℝ) : ℝ := (w s - wI s) / piW 0 (pII s) (vII s) s

/-- The integral `∫ F dμ*` of a function `F(u, p, v, s)` of the type. -/
def integ (F : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..0.36, F u u (vI u) (sI u) * rhoI u)
    + ∫ s in (0 : ℝ)..0.95, F 0 (pII s) (vII s) s * rhoII s

/-- `M = μ*(all types)`: the number of pairs per native buyer. -/
def M : ℝ := integ fun _ _ _ _ => 1

/-- `∫ π_b dμ*`: the number of full partners per native buyer. -/
def B : ℝ := integ piB

/-- `x(1) = γ + ∫ (G - π_b) dμ*`: the final position of the frontier, in the per-pair form of
Lemma D.1. -/
def x1 : ℝ := gam + integ fun u p v s => G u p v s - piB u p v s

/-- The reserve term `L` of (D.10), with `y₁ = 1 - x(1)`. -/
def L : ℝ := if 1 - x1 < q then q * Real.log (q / (1 - x1)) - q + (1 - x1) else 0

/-- The ratio `R(μ*)` of (D.11). -/
def R : ℝ := (x1 + B + L) / (1 + M)

end

end Profile
