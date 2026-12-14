import RandomOrderCert.HiddenTarget.Scalar.Lower

/-!
# The scalar inequality for `k ≥ 2`: the upper side `r > 1` (Appendix B)

Here `x = r - 1 > 0`, `U = 3/2 - (13/14) s`, `W = 2 + (4/3) s`, `V = W - U`, `D = W + U x`,
`ω = x / D`, and `u ≤ 0`.
-/

namespace HiddenTarget
namespace Scalar

open Cert

/-- Minimizing over `ν ≥ 0` (the AM–GM step): if `g ≥ 0` and `g² ≤ a (a - c)`, then
`a ν² / (1 + ν) - c ν ≥ - c² / N` with `N = 2a - c + 2g ≤ (√a + √(a - c))²`. -/
lemma amgm_min {a c g N ν : ℝ} (ha : 0 < a) (hac : 0 < a - c) (hg : 0 ≤ g)
    (hg2 : g ^ 2 ≤ a * (a - c)) (hN : N = 2 * a - c + 2 * g) (hν : 0 ≤ ν) :
    -(c ^ 2 / N) ≤ a * ν ^ 2 / (1 + ν) - c * ν := by
  have hNpos : 0 < N := by rw [hN]; linarith
  have h1ν : 0 < 1 + ν := by linarith
  have e4 : 4 * N * (a - c) - (N - c) ^ 2 = 4 * (a * (a - c) - g ^ 2) := by rw [hN]; ring
  have h4 : (N - c) ^ 2 ≤ 4 * N * (a - c) := by linarith
  have hdisc : (c * (N - c)) ^ 2 ≤ 4 * (N * (a - c)) * c ^ 2 := by
    have := mul_le_mul_of_nonneg_left h4 (sq_nonneg c)
    linarith
  have hnum := quad_nonneg (mul_pos hNpos hac) hdisc ν
  have e : a * ν ^ 2 / (1 + ν) - c * ν + c ^ 2 / N
      = (N * (a - c) * ν ^ 2 - c * (N - c) * ν + c ^ 2) / ((1 + ν) * N) := by
    field_simp
    ring
  have : 0 ≤ a * ν ^ 2 / (1 + ν) - c * ν + c ^ 2 / N := by
    rw [e]
    exact div_nonneg hnum (mul_pos h1ν hNpos).le
  linarith

/-! ## Facts about `ω = x / D` -/

section facts

variable {s x U W V D ω : ℝ}

/-- `√(a (a - c)) ≥ 7/4 + (5/3) s ω`, in squared form, where `a = 7/4 + x` and
`a - c = 7/4 - (1 - s) ω K`. -/
lemma upper_gsq (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : 0 < x)
    (hU : U = 3 / 2 - 13 / 14 * s) (hW : W = 2 + 4 / 3 * s) (hV : V = W - U)
    (hD : D = W + U * x) (hω : ω = x / D) :
    (7 / 4 + 5 / 3 * s * ω) ^ 2 ≤ (7 / 4 + x) * (7 / 4 - (1 - s) * ω * (2 + V * ω)) := by
  have hU0 : 0 < U := by rw [hU]; linarith
  have hW0 : 0 < W := by rw [hW]; linarith
  have hD0 : 0 < D := by rw [hD]; positivity
  have id1 : D ^ 2 * ((7 / 4 + x) * (7 / 4 - (1 - s) * ω * (2 + V * ω)) - (7 / 4 + 5 / 3 * s * ω) ^ 2)
      = x ^ 2 * ((121 * s ^ 2 - 108 * s + 27) / 72 + x * ((643 * s ^ 2 - 598 * s + 147) / 336)) := by
    rw [hω]
    field_simp
    rw [hD, hV, hW, hU]
    ring
  have hq1 : 0 < 121 * s ^ 2 - 108 * s + 27 := by nlinarith [sq_nonneg (11 * s - 54 / 11)]
  have hq2 : 0 < 643 * s ^ 2 - 598 * s + 147 := by nlinarith [sq_nonneg (643 * s - 299)]
  have h1 : 0 ≤ D ^ 2 * ((7 / 4 + x) * (7 / 4 - (1 - s) * ω * (2 + V * ω))
      - (7 / 4 + 5 / 3 * s * ω) ^ 2) := by
    rw [id1]; positivity
  have := (mul_nonneg_iff_of_pos_left (pow_pos hD0 2)).mp h1
  linarith

/-- `N ≥ 7`. -/
lemma upper_N7 (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : 0 < x)
    (hU : U = 3 / 2 - 13 / 14 * s) (hW : W = 2 + 4 / 3 * s) (hV : V = W - U)
    (hD : D = W + U * x) (hω : ω = x / D) :
    7 ≤ 7 + x + ω * (W - 4 * (1 - s)) - (1 - s) * V * ω ^ 2 := by
  have hU0 : 0 < U := by rw [hU]; linarith
  have hW0 : 0 < W := by rw [hW]; linarith
  have hD0 : 0 < D := by rw [hD]; positivity
  have hw : 0 ≤ 1 - s := by linarith
  have e : D ^ 2 * (x + ω * (W - 4 * (1 - s)) - (1 - s) * V * ω ^ 2)
      = x * (20 * s / 3 * D + x * (W * (1 / 2 + s / 14) + (1 - s) * U) + U ^ 2 * x ^ 2) := by
    rw [hω]
    field_simp
    rw [hD, hV, hW, hU]
    ring
  have h1 : 0 ≤ D ^ 2 * (x + ω * (W - 4 * (1 - s)) - (1 - s) * V * ω ^ 2) := by
    rw [e]; positivity
  have := (mul_nonneg_iff_of_pos_left (pow_pos hD0 2)).mp h1
  linarith

/-- The key affine estimate (B.6). -/
lemma upper_affine (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : 0 < x)
    (hU : U = 3 / 2 - 13 / 14 * s) (hW : W = 2 + 4 / 3 * s) (hV : V = W - U)
    (hD : D = W + U * x) (hω : ω = x / D) :
    (D + (1 - s) * (2 + V * ω)) ^ 2
      ≤ (7 + x + ω * (W - 4 * (1 - s)) - (1 - s) * V * ω ^ 2)
          * ((W + 2 * (1 - s)) ^ 2 / 7 + U ^ 2 * x) := by
  have hU0 : 0 < U := by rw [hU]; linarith
  have hW0 : 0 < W := by rw [hW]; linarith
  have hD0 : 0 < D := by rw [hD]; positivity
  have idJ : D ^ 2 * ((7 + x + ω * (W - 4 * (1 - s)) - (1 - s) * V * ω ^ 2)
        * ((W + 2 * (1 - s)) ^ 2 / 7 + U ^ 2 * x)
      - (D + (1 - s) * (2 + V * ω)) ^ 2) = pJ s x := by
    unfold pJ
    rw [hω]
    field_simp
    rw [hD, hV, hW, hU]
    ring
  have h1 : 0 ≤ D ^ 2 * ((7 + x + ω * (W - 4 * (1 - s)) - (1 - s) * V * ω ^ 2)
        * ((W + 2 * (1 - s)) ^ 2 / 7 + U ^ 2 * x)
      - (D + (1 - s) * (2 + V * ω)) ^ 2) := by
    rw [idJ]; exact pJ_nonneg hs0 hs1 hx.le
  have := (mul_nonneg_iff_of_pos_left (pow_pos hD0 2)).mp h1
  linarith

/-- The term with `β`: `m (1 + x) (2 - U ω)² ≤ m (4 + x) + s² (1 - s) (1 + x/3)`. -/
lemma upper_beta (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : 0 < x)
    (hU : U = 3 / 2 - 13 / 14 * s) (hW : W = 2 + 4 / 3 * s) (hV : V = W - U)
    (hD : D = W + U * x) (hω : ω = x / D) :
    3 / 8 * s * (1 - s) * ((1 + x) * (2 - U * ω) ^ 2)
      ≤ 3 / 8 * s * (1 - s) * (4 + x) + s ^ 2 * (1 - s) * (1 + x / 3) := by
  have hU0 : 0 < U := by rw [hU]; linarith
  have hW0 : 0 < W := by rw [hW]; linarith
  have hV0 : 0 < V := by rw [hV, hW, hU]; linarith
  have hD0 : 0 < D := by rw [hD]; positivity
  have hw : 0 ≤ 1 - s := by linarith
  have id2 : (1 + x) * (2 - U * ω) ^ 2 = 4 + x + 54 / 7 * s * ω - U * V * ω ^ 2 := by
    rw [hω]
    field_simp
    rw [hD, hV, hW, hU]
    ring
  have h3ω : 3 * ω ≤ 1 + x / 3 := by
    rw [hω, mul_div_assoc', div_le_iff₀ hD0, hD, hW, hU]
    nlinarith [mul_nonneg hw (sq_nonneg (x - 5 / 6)), mul_nonneg hs0 (sq_nonneg (x - 83 / 24))]
  rw [id2]
  have h1 : 0 ≤ 3 / 8 * s * (1 - s) * (U * V * ω ^ 2) := by positivity
  have h2 : 0 ≤ s ^ 2 * (1 - s) := by positivity
  have h3 := mul_le_mul_of_nonneg_left h3ω h2
  nlinarith

end facts

/-- The two terms of (B.3) that involve `u`, minimized over `u ≤ 0` and estimated by (B.6). -/
lemma upper_min {s t x u U W V D ω : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (hx : 0 < x)
    (hu : u ≤ 0) (hU : U = 3 / 2 - 13 / 14 * s) (hW : W = 2 + 4 / 3 * s) (hV : V = W - U)
    (hD : D = W + U * x) (hω : ω = x / D) :
    -((kap + t) / t * (ω ^ 2 * ((W + 2 * (1 - s)) ^ 2 / 7 + U ^ 2 * x)))
      ≤ ω * (D + (1 - s) * (2 + V * ω)) * u + t * (7 / 4 + x) / (kap + t - t * u) * u ^ 2 := by
  have hk := kap_pos
  have hkt : 0 < kap + t := by linarith
  have hU0 : 0 < U := by rw [hU]; linarith
  have hW0 : 0 < W := by rw [hW]; linarith
  have hD0 : 0 < D := by rw [hD]; positivity
  have hω0 : 0 < ω := by rw [hω]; positivity
  have hωD : ω * D = x := by rw [hω]; field_simp
  have hgsq := upper_gsq hs0.le hs1.le hx hU hW hV hD hω
  have hN7 := upper_N7 hs0.le hs1.le hx hU hW hV hD hω
  have hJ := upper_affine hs0.le hs1.le hx hU hW hV hD hω
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ω * (D + (1 - s) * (2 + V * ω)) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 7 + x + ω * (W - 4 * (1 - s)) - (1 - s) * V * ω ^ 2 := ⟨_, rfl⟩
  obtain ⟨Cx, hCx⟩ : ∃ Cx : ℝ, Cx = (W + 2 * (1 - s)) ^ 2 / 7 + U ^ 2 * x := ⟨_, rfl⟩
  rw [← hc, ← hCx]
  rw [← hN, ← hCx] at hJ
  rw [← hN] at hN7
  have hN0 : 0 < N := by linarith only [hN7]
  have hac : 7 / 4 + x - c = 7 / 4 - (1 - s) * ω * (2 + V * ω) := by
    rw [hc]; linear_combination -hωD
  rw [← hac] at hgsq
  have ha0 : 0 < 7 / 4 + x := by linarith only [hx]
  have hg0 : 0 < 7 / 4 + 5 / 3 * s * ω := by positivity
  have hac0 : 0 < 7 / 4 + x - c := by
    have h1 : 0 < (7 / 4 + x) * (7 / 4 + x - c) := lt_of_lt_of_le (pow_pos hg0 2) hgsq
    exact (pos_iff_pos_of_mul_pos h1).mp ha0
  have hNeq : N = 2 * (7 / 4 + x) - c + 2 * (7 / 4 + 5 / 3 * s * ω) := by
    rw [hN, hc, hW]; linear_combination hωD
  have hc2 : c ^ 2 / N ≤ ω ^ 2 * Cx := by
    rw [div_le_iff₀ hN0, hc, mul_pow]
    have := mul_le_mul_of_nonneg_left hJ (sq_nonneg ω)
    linarith only [this]
  clear hJ hN7 hN hCx hc hac hU hW hV hD hω
  -- minimize over `u`
  obtain ⟨ν, hν⟩ : ∃ ν, ν = -(t * u) / (kap + t) := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := by
    rw [hν]
    apply div_nonneg _ hkt.le
    have := mul_nonneg ht0.le (neg_nonneg.mpr hu)
    linarith only [this]
  have h1ν : 0 < 1 + ν := by linarith only [hν0]
  have hu_eq : u = -((kap + t) * ν / t) := by rw [hν]; field_simp
  have hden : kap + t - t * u = (kap + t) * (1 + ν) := by rw [hu_eq]; field_simp; ring
  have e : c * u + t * (7 / 4 + x) / (kap + t - t * u) * u ^ 2
      = (kap + t) / t * ((7 / 4 + x) * ν ^ 2 / (1 + ν) - c * ν) := by
    rw [hden, hu_eq]; field_simp; ring
  rw [e]
  have hmin := amgm_min ha0 hac0 hg0.le hgsq hNeq hν0
  have hpos : 0 ≤ (kap + t) / t := by positivity
  have := mul_le_mul_of_nonneg_left (by linarith only [hmin, hc2] :
    -(ω ^ 2 * Cx) ≤ (7 / 4 + x) * ν ^ 2 / (1 + ν) - c * ν) hpos
  linarith only [this]

/-- The first term of (B.5): `D₁ D / D_t ≥ W₁ W / W_t + x U₁ U / U_t`. -/
lemma upper_first {s t x U W D Ut Wt Dt : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1)
    (hx : 0 < x) (hU : U = 3 / 2 - 13 / 14 * s) (hW : W = 2 + 4 / 3 * s) (hD : D = W + U * x)
    (hUt : Ut = 3 / 2 - 13 / 14 * t) (hWt : Wt = 2 + 4 / 3 * t) (hDt : Dt = Wt + Ut * x) :
    10 / 3 * W / Wt + x * (4 / 7 * U / Ut) ≤ (10 / 3 + 4 / 7 * x) * D / Dt := by
  have hUt0 : 0 < Ut := by rw [hUt]; linarith
  have hWt0 : 0 < Wt := by rw [hWt]; linarith
  have hDt0 : 0 < Dt := by rw [hDt]; positivity
  have id3 : (10 / 3 + 4 / 7 * x) * D / Dt - (10 / 3 * W / Wt + x * (4 / 7 * U / Ut))
      = x * (27 / 7) ^ 2 * (1 - t) * (t - s) / (Wt * Ut * Dt) := by
    field_simp
    rw [hDt, hD, hW, hU, hWt, hUt]
    ring
  have h1 : 0 ≤ x * (27 / 7) ^ 2 * (1 - t) * (t - s) / (Wt * Ut * Dt) := by
    apply div_nonneg _ (by positivity)
    have h2 : 0 ≤ 1 - t := by linarith
    have h3 : 0 ≤ t - s := by linarith
    positivity
  linarith

/-- The intercept: `A₀ ≥ Q₀`. -/
lemma upper_intercept {s t W Wt : ℝ} (hts : t / 2 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1)
    (hW : W = 2 + 4 / 3 * s) (hWt : Wt = 2 + 4 / 3 * t) :
    0 ≤ t * (10 / 3 * W / Wt) + (1 - s) * W
      - ((kap + t) * (W + 2 * (1 - s)) ^ 2 / 7 + 4 * (3 / 8 * s * (1 - s)) + 1 / 6) := by
  have hWt0 : 0 < Wt := by rw [hWt]; linarith
  have e : Wt * (t * (10 / 3 * W / Wt) + (1 - s) * W
      - ((kap + t) * (W + 2 * (1 - s)) ^ 2 / 7 + 4 * (3 / 8 * s * (1 - s)) + 1 / 6)) = pA0 s t := by
    unfold pA0 kap
    field_simp
    rw [hW, hWt]
    ring
  have h1 : 0 ≤ Wt * (t * (10 / 3 * W / Wt) + (1 - s) * W
      - ((kap + t) * (W + 2 * (1 - s)) ^ 2 / 7 + 4 * (3 / 8 * s * (1 - s)) + 1 / 6)) := by
    rw [e]; exact pA0_nonneg ht1 hst (by linarith)
  exact (mul_nonneg_iff_of_pos_left hWt0).mp h1

/-- The slope: `A₁ ≥ Q₁`. -/
lemma upper_slope {s t U W Ut : ℝ} (hts : t / 2 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1)
    (hU : U = 3 / 2 - 13 / 14 * s) (hW : W = 2 + 4 / 3 * s) (hUt : Ut = 3 / 2 - 13 / 14 * t) :
    0 ≤ t * (4 / 7 * U / Ut) + (1 - s) * W
      - ((kap + t) * U ^ 2 + 3 / 8 * s * (1 - s) + s ^ 2 * (1 - s) / 3) := by
  have hUt0 : 0 < Ut := by rw [hUt]; linarith
  have e : Ut * (t * (4 / 7 * U / Ut) + (1 - s) * W
      - ((kap + t) * U ^ 2 + 3 / 8 * s * (1 - s) + s ^ 2 * (1 - s) / 3)) = pA1 s t := by
    unfold pA1 kap
    field_simp
    rw [hW, hU, hUt]
    ring
  have h1 : 0 ≤ Ut * (t * (4 / 7 * U / Ut) + (1 - s) * W
      - ((kap + t) * U ^ 2 + 3 / 8 * s * (1 - s) + s ^ 2 * (1 - s) / 3)) := by
    rw [e]; exact pA1_nonneg ht1 hst (by linarith)
  exact (mul_nonneg_iff_of_pos_left hUt0).mp h1

/-- The right-hand side of (B.3) is nonnegative on the upper side: `r = 1 + x > 1`, `u ≤ 0`.
Here `b = t / (κ + t)`, so that `((1 - b) t + b r) / (1 - b u) = t (7/4 + x) / (κ + t - t u)`,
and `β = (3/8) ψ_s'(r)²` with `ψ_s'(r) = ω (2 - U ω) ≥ 0`. -/
theorem upper_side {s t x u U W V D ω Ut Wt Dt : ℝ} (hts : t / 2 ≤ s) (hst : s < t)
    (ht1 : t ≤ 1) (hx : 0 < x) (hu : u ≤ 0)
    (hU : U = 3 / 2 - 13 / 14 * s) (hW : W = 2 + 4 / 3 * s) (hV : V = W - U)
    (hD : D = W + U * x) (hω : ω = x / D)
    (hUt : Ut = 3 / 2 - 13 / 14 * t) (hWt : Wt = 2 + 4 / 3 * t) (hDt : Dt = Wt + Ut * x) :
    0 ≤ ω ^ 2 * ((10 / 3 + 4 / 7 * x) * D / Dt + (1 - s) * (1 + x) * W / t)
        - s * (1 - s) * (1 + x) / t * (3 / 8 * (ω * (2 - U * ω)) ^ 2)
        + ω * (D + (1 - s) * (2 + V * ω)) * u
        + t * (7 / 4 + x) / (kap + t - t * u) * u ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have hmin := upper_min hs0 hs1 ht0 hx hu hU hW hV hD hω
  have hβ := upper_beta hs0.le hs1.le hx hU hW hV hD hω
  have hfirst := upper_first hs0.le hst.le ht1 hx hU hW hD hUt hWt hDt
  have hA0 := upper_intercept hts hst.le ht1 hW hWt
  have hA1 := upper_slope hts hst.le ht1 hU hW hUt
  have hs2 : s ^ 2 * (1 - s) ≤ 1 / 6 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + 1 / 3) (sq_nonneg (s - 2 / 3))]
  have hD0 : 0 < D := by
    have hU0 : 0 < U := by rw [hU]; linarith
    have hW0 : 0 < W := by rw [hW]; linarith
    rw [hD]; positivity
  have hω0 : 0 < ω := by rw [hω]; positivity
  clear hU hW hV hD hω hUt hWt hDt
  -- the inequality (B.5)
  have hbr : 0 ≤ t * ((10 / 3 + 4 / 7 * x) * D / Dt) + (1 - s) * (1 + x) * W
      - 3 / 8 * s * (1 - s) * ((1 + x) * (2 - U * ω) ^ 2)
      - (kap + t) * ((W + 2 * (1 - s)) ^ 2 / 7 + U ^ 2 * x) := by
    have h1 := mul_le_mul_of_nonneg_left hfirst ht0.le
    have h2 := mul_nonneg hA1 hx.le
    linarith only [h1, h2, hA0, hβ, hs2]
  have hfin : ω ^ 2 * ((10 / 3 + 4 / 7 * x) * D / Dt + (1 - s) * (1 + x) * W / t)
        - s * (1 - s) * (1 + x) / t * (3 / 8 * (ω * (2 - U * ω)) ^ 2)
        + ω * (D + (1 - s) * (2 + V * ω)) * u
        + t * (7 / 4 + x) / (kap + t - t * u) * u ^ 2
      = ω ^ 2 / t * (t * ((10 / 3 + 4 / 7 * x) * D / Dt) + (1 - s) * (1 + x) * W
          - 3 / 8 * s * (1 - s) * ((1 + x) * (2 - U * ω) ^ 2)
          - (kap + t) * ((W + 2 * (1 - s)) ^ 2 / 7 + U ^ 2 * x))
        + (ω * (D + (1 - s) * (2 + V * ω)) * u + t * (7 / 4 + x) / (kap + t - t * u) * u ^ 2
          + (kap + t) / t * (ω ^ 2 * ((W + 2 * (1 - s)) ^ 2 / 7 + U ^ 2 * x))) := by
    field_simp
    ring
  rw [hfin]
  have h1 : 0 ≤ ω ^ 2 / t * (t * ((10 / 3 + 4 / 7 * x) * D / Dt) + (1 - s) * (1 + x) * W
      - 3 / 8 * s * (1 - s) * ((1 + x) * (2 - U * ω) ^ 2)
      - (kap + t) * ((W + 2 * (1 - s)) ^ 2 / 7 + U ^ 2 * x)) :=
    mul_nonneg (by positivity) hbr
  linarith only [h1, hmin]

end Scalar
end HiddenTarget
