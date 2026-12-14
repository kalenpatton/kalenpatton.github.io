import RandomOrderCert.HiddenTarget.Scalar.FirstStep
import RandomOrderCert.HiddenTarget.Scalar.Upper

/-!
# The scalar inequality (Lemma 5.4)

`Rk_nonneg` is the case `k ≥ 2`; the case `k = 1` is `Rk_one` in `FirstStep.lean`.

The proof follows Appendix B: the rewriting (B.3) expresses `R_k / (t q)` as a quadratic
expression in `u = 1 - q r / t`; if `ω u > 0` the expression is at least its value at `u = 0`,
and otherwise it is nonnegative by `lower_side` (`r ≤ 1`) or `upper_side` (`r > 1`).
-/

namespace HiddenTarget
namespace Scalar

/-! ## The rewriting (B.3) -/

/-- The first two terms of `R_k`, for `u ≥ 0` (`b = 1/3`). -/
lemma rewrite_alpha_pos (t r u q E : ℝ) (hr : r ≠ 0) (hE : E ≠ 0) (eE : E = 3 - u)
    (hq : q = t * (1 - u) / r) :
    (t - q) * t * u - t ^ 2 * (1 - q) * (2 * u ^ 2 / E)
      = t * q * ((r - 1) * u + (2 * t + r) / E * u ^ 2) := by
  have hu : u = 3 - E := by linarith
  subst hu hq
  field_simp
  ring

/-- The first two terms of `R_k`, for `u < 0` (`b = t / (κ + t)`). -/
lemma rewrite_alpha_neg (t r u q k E : ℝ) (hr : r ≠ 0) (hE : E ≠ 0) (ht : t ≠ 0)
    (eE : E = k + t - t * u) (hq : q = t * (1 - u) / r) :
    (t - q) * t * u - t ^ 2 * (1 - q) * (k * u ^ 2 / E)
      = t * q * ((r - 1) * u + t * (k + r) / E * u ^ 2) := by
  have hu : u = (k + t - E) / t := by field_simp; linarith
  subst hu hq
  field_simp
  ring

/-- The term `-C_k(r, t u)` of `R_k`, on either side: `D = W + U (r - 1)` is `D_s(r)`,
`Dt` is `D_t(r)` and `D1` is `D_1(r)`. -/
lemma rewrite_C (s t r u U W D Dt D1 β : ℝ) (hD : D ≠ 0) (hDt : Dt ≠ 0) (ht : t ≠ 0)
    (hts : t - s ≠ 0) (eD : D = W + U * (r - 1))
    (eD1 : (1 - s) * Dt - (1 - t) * D = (t - s) * D1) :
    -((lam t * ((r - 1) ^ 2 / Dt) - lam s * ((r - 1) ^ 2 / D)) / (t - s)
        + (1 - s) * (-((r - 1) / D * (2 + (W - U) * ((r - 1) / D)))) * (t * u - 1 + r)
        + r * s * (1 - s) * β)
      = t * (((r - 1) / D) ^ 2 * (D1 * D / Dt + (1 - s) * r * W / t) - s * (1 - s) * r / t * β
          + (1 - s) * ((r - 1) / D) * (2 + (W - U) * ((r - 1) / D)) * u) := by
  have hW : W = D - U * (r - 1) := by linarith
  have hD1 : D1 = ((1 - s) * Dt - (1 - t) * D) / (t - s) := by field_simp; linarith
  subst hW hD1
  unfold lam
  field_simp
  ring

/-- `-C_k(r, t u)` on the lower side. -/
lemma Ck_lower {s t r : ℝ} (hs0 : 0 < s) (ht0 : 0 < t) (hst : s < t) (hr1 : r ≤ 1) (u : ℝ) :
    -Ck t s r (t * u)
      = t * (((r - 1) / (2 / 3 + 2 * s)) ^ 2
            * (8 / 3 * (2 / 3 + 2 * s) / (2 / 3 + 2 * t) + (1 - s) * r * (2 / 3 + 2 * s) / t)
          - s * (1 - s) * r / t * beta s (dpsi s r)
          + (1 - s) * ((r - 1) / (2 / 3 + 2 * s))
              * (2 + (2 / 3 + 2 * s) * ((r - 1) / (2 / 3 + 2 * s))) * u) := by
  have hV : 0 < 2 / 3 + 2 * s := by linarith
  have hVt : 0 < 2 / 3 + 2 * t := by linarith
  have hchi : chi s r = -((r - 1) / (2 / 3 + 2 * s)
      * (2 + (2 / 3 + 2 * s - 0) * ((r - 1) / (2 / 3 + 2 * s)))) := by
    rw [chi_of_le hs0.le hr1]; field_simp; ring
  have key := rewrite_C s t r u 0 (2 / 3 + 2 * s) (2 / 3 + 2 * s) (2 / 3 + 2 * t) (8 / 3)
    (beta s (dpsi s r)) hV.ne' hVt.ne' ht0.ne' (sub_pos.2 hst).ne' (by ring) (by ring)
  rw [Ck, Delta, psi, psi, Dv_of_le hr1, Dv_of_le hr1, hchi, key]
  ring

/-- `-C_k(r, t u)` on the upper side. -/
lemma Ck_upper {s t r : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) (hst : s < t)
    (hr1 : 1 < r) (u : ℝ) :
    -Ck t s r (t * u)
      = t * (((r - 1) / Dv s r) ^ 2
            * ((10 / 3 + 4 / 7 * (r - 1)) * Dv s r / Dv t r + (1 - s) * r * (2 + 4 / 3 * s) / t)
          - s * (1 - s) * r / t * (3 / 8 * dpsi s r ^ 2)
          + (1 - s) * ((r - 1) / Dv s r)
              * (2 + (2 + 4 / 3 * s - (3 / 2 - 13 / 14 * s)) * ((r - 1) / Dv s r)) * u) := by
  have hD : 0 < Dv s r := Dv_pos hs0.le hs1.le
  have hDt : 0 < Dv t r := Dv_pos ht0.le ht1
  have hchi : chi s r = -((r - 1) / Dv s r
      * (2 + (2 + 4 / 3 * s - (3 / 2 - 13 / 14 * s)) * ((r - 1) / Dv s r))) := by
    rw [chi_of_gt hs0.le hs1.le hr1]; ring
  have hβ : beta s (dpsi s r) = 3 / 8 * dpsi s r ^ 2 :=
    beta_of_nonneg (dpsi_nonneg_of_gt hs0.le hs1.le hr1)
  have key := rewrite_C s t r u (3 / 2 - 13 / 14 * s) (2 + 4 / 3 * s) (Dv s r) (Dv t r)
    (10 / 3 + 4 / 7 * (r - 1)) (3 / 8 * dpsi s r ^ 2) hD.ne' hDt.ne' ht0.ne' (sub_pos.2 hst).ne'
    (Dv_of_gt hr1) (by rw [Dv_of_gt hr1, Dv_of_gt hr1]; ring)
  rw [Ck, Delta, psi, psi, hchi, hβ, key]

/-! ## Lemma 5.4 for `k ≥ 2` -/

/-- Lemma 5.4 for `k ≥ 2`: the only properties of `s = (k-1)/n` and `t = k/n` that are used
are `t / 2 ≤ s < t ≤ 1`. -/
theorem Rk_nonneg {t s q r : ℝ} (hts : t / 2 ≤ s) (hst : s < t) (ht1 : t ≤ 1)
    (hq0 : 0 < q) (_hq1 : q ≤ 1) (hr : 0 < r) : 0 ≤ Rk t s q r := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have hk := kap_pos
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - q * r / t := ⟨_, rfl⟩
  have hu1 : u < 1 := by
    have : 0 < q * r / t := by positivity
    rw [hu]; linarith
  have hq : q = t * (1 - u) / r := by rw [hu]; field_simp; ring
  have hRk : Rk t s q r
      = (t - q) * t * u - t ^ 2 * (1 - q) * alpha t u - q * Ck t s r (t * u) := by
    rw [Rk, ← hu]
  rw [hRk]
  have htq : 0 ≤ t * q := (mul_pos ht0 hq0).le
  have h3u : 0 < 3 - u := by linarith
  rcases le_or_gt r 1 with hr1 | hr1
  · -- the lower side
    have hV : 0 < 2 / 3 + 2 * s := by linarith
    have hC := Ck_lower hs0 ht0 hst hr1 u
    have hlin : (r - 1) / (2 / 3 + 2 * s)
          * (2 / 3 + 2 * s + (1 - s) * (2 + (2 / 3 + 2 * s) * ((r - 1) / (2 / 3 + 2 * s))))
        = (r - 1) + (1 - s) * ((r - 1) / (2 / 3 + 2 * s))
            * (2 + (2 / 3 + 2 * s) * ((r - 1) / (2 / 3 + 2 * s))) := by
      field_simp
    rcases le_or_gt 0 u with hu0 | hu0
    · have hα := rewrite_alpha_pos t r u q (3 - u) hr.ne' h3u.ne' rfl hq
      have hL := lower_side hts hst ht1 hr hr1 hu0 hu1.le
      rw [hlin] at hL
      have e : (t - q) * t * u - t ^ 2 * (1 - q) * alpha t u - q * Ck t s r (t * u)
          = t * q * (((r - 1) / (2 / 3 + 2 * s)) ^ 2
              * (8 / 3 * (2 / 3 + 2 * s) / (2 / 3 + 2 * t) + (1 - s) * r * (2 / 3 + 2 * s) / t)
            - s * (1 - s) * r / t * beta s (dpsi s r)
            + ((r - 1) + (1 - s) * ((r - 1) / (2 / 3 + 2 * s))
                * (2 + (2 / 3 + 2 * s) * ((r - 1) / (2 / 3 + 2 * s)))) * u
            + (2 * t + r) / (3 - u) * u ^ 2) := by
        rw [alpha_of_nonneg hu0]
        linear_combination hα + q * hC
      rw [e]
      exact mul_nonneg htq hL
    · have hE : 0 < kap + t - t * u := by nlinarith
      have hα := rewrite_alpha_neg t r u q kap (kap + t - t * u) hr.ne' hE.ne' ht0.ne' rfl hq
      have hL := lower_side hts hst ht1 hr hr1 (u := 0) le_rfl zero_le_one
      rw [hlin] at hL
      have e : (t - q) * t * u - t ^ 2 * (1 - q) * alpha t u - q * Ck t s r (t * u)
          = t * q * (((r - 1) / (2 / 3 + 2 * s)) ^ 2
              * (8 / 3 * (2 / 3 + 2 * s) / (2 / 3 + 2 * t) + (1 - s) * r * (2 / 3 + 2 * s) / t)
            - s * (1 - s) * r / t * beta s (dpsi s r)
            + ((r - 1) + (1 - s) * ((r - 1) / (2 / 3 + 2 * s))
                * (2 + (2 / 3 + 2 * s) * ((r - 1) / (2 / 3 + 2 * s)))) * u
            + t * (kap + r) / (kap + t - t * u) * u ^ 2) := by
        rw [alpha_of_neg hu0]
        linear_combination hα + q * hC
      rw [e]
      apply mul_nonneg htq
      -- the coefficient of `u` is nonpositive and `u < 0`
      have hVω : (2 / 3 + 2 * s) * ((r - 1) / (2 / 3 + 2 * s)) = r - 1 := by field_simp
      have hω : (r - 1) / (2 / 3 + 2 * s) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hV.le
      have hcoef : (r - 1) + (1 - s) * ((r - 1) / (2 / 3 + 2 * s))
          * (2 + (2 / 3 + 2 * s) * ((r - 1) / (2 / 3 + 2 * s))) ≤ 0 := by
        rw [hVω]
        have h1 : (1 - s) * ((r - 1) / (2 / 3 + 2 * s)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hω
        have h2 : (1 - s) * ((r - 1) / (2 / 3 + 2 * s)) * (2 + (r - 1)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h1 (by linarith)
        linarith
      have h1 := mul_nonneg_of_nonpos_of_nonpos hcoef hu0.le
      have h2 : 0 ≤ t * (kap + r) / (kap + t - t * u) * u ^ 2 := by positivity
      linarith
  · -- the upper side
    have hx : 0 < r - 1 := by linarith
    have hD : 0 < Dv s r := Dv_pos hs0.le hs1.le
    have hDeq := Dv_of_gt (v := s) hr1
    have hDteq := Dv_of_gt (v := t) hr1
    have hC := Ck_upper hs0 hs1 ht0 ht1 hst hr1 u
    have hdpsi := dpsi_of_gt (v := s) hr1
    have hlin : (r - 1) / Dv s r * (Dv s r + (1 - s)
          * (2 + (2 + 4 / 3 * s - (3 / 2 - 13 / 14 * s)) * ((r - 1) / Dv s r)))
        = (r - 1) + (1 - s) * ((r - 1) / Dv s r)
            * (2 + (2 + 4 / 3 * s - (3 / 2 - 13 / 14 * s)) * ((r - 1) / Dv s r)) := by
      field_simp
    have h1x : 1 + (r - 1) = r := by ring
    rcases lt_or_ge u 0 with hu0 | hu0
    · have hE : 0 < kap + t - t * u := by nlinarith
      have hα := rewrite_alpha_neg t r u q kap (kap + t - t * u) hr.ne' hE.ne' ht0.ne' rfl hq
      have hUp := upper_side hts hst ht1 hx hu0.le (U := 3 / 2 - 13 / 14 * s)
        (W := 2 + 4 / 3 * s) (V := 2 + 4 / 3 * s - (3 / 2 - 13 / 14 * s)) (D := Dv s r)
        (ω := (r - 1) / Dv s r) (Ut := 3 / 2 - 13 / 14 * t) (Wt := 2 + 4 / 3 * t) (Dt := Dv t r)
        rfl rfl rfl hDeq rfl rfl rfl hDteq
      rw [hlin, h1x, ← hdpsi] at hUp
      have hkr : (7 : ℝ) / 4 + (r - 1) = kap + r := by unfold kap; ring
      rw [hkr] at hUp
      have e : (t - q) * t * u - t ^ 2 * (1 - q) * alpha t u - q * Ck t s r (t * u)
          = t * q * (((r - 1) / Dv s r) ^ 2
              * ((10 / 3 + 4 / 7 * (r - 1)) * Dv s r / Dv t r + (1 - s) * r * (2 + 4 / 3 * s) / t)
            - s * (1 - s) * r / t * (3 / 8 * dpsi s r ^ 2)
            + ((r - 1) + (1 - s) * ((r - 1) / Dv s r)
                * (2 + (2 + 4 / 3 * s - (3 / 2 - 13 / 14 * s)) * ((r - 1) / Dv s r))) * u
            + t * (kap + r) / (kap + t - t * u) * u ^ 2) := by
        rw [alpha_of_neg hu0]
        linear_combination hα + q * hC
      rw [e]
      exact mul_nonneg htq hUp
    · have hα := rewrite_alpha_pos t r u q (3 - u) hr.ne' h3u.ne' rfl hq
      have hUp := upper_side hts hst ht1 hx (u := 0) le_rfl (U := 3 / 2 - 13 / 14 * s)
        (W := 2 + 4 / 3 * s) (V := 2 + 4 / 3 * s - (3 / 2 - 13 / 14 * s)) (D := Dv s r)
        (ω := (r - 1) / Dv s r) (Ut := 3 / 2 - 13 / 14 * t) (Wt := 2 + 4 / 3 * t) (Dt := Dv t r)
        rfl rfl rfl hDeq rfl rfl rfl hDteq
      rw [hlin, h1x, ← hdpsi] at hUp
      have e : (t - q) * t * u - t ^ 2 * (1 - q) * alpha t u - q * Ck t s r (t * u)
          = t * q * (((r - 1) / Dv s r) ^ 2
              * ((10 / 3 + 4 / 7 * (r - 1)) * Dv s r / Dv t r + (1 - s) * r * (2 + 4 / 3 * s) / t)
            - s * (1 - s) * r / t * (3 / 8 * dpsi s r ^ 2)
            + ((r - 1) + (1 - s) * ((r - 1) / Dv s r)
                * (2 + (2 + 4 / 3 * s - (3 / 2 - 13 / 14 * s)) * ((r - 1) / Dv s r))) * u
            + (2 * t + r) / (3 - u) * u ^ 2) := by
        rw [alpha_of_nonneg hu0]
        linear_combination hα + q * hC
      rw [e]
      apply mul_nonneg htq
      -- the coefficient of `u` is nonnegative and `u ≥ 0`
      have hω : 0 ≤ (r - 1) / Dv s r := div_nonneg hx.le hD.le
      have hV : 0 ≤ 2 + 4 / 3 * s - (3 / 2 - 13 / 14 * s) := by linarith
      have hcoef : 0 ≤ (r - 1) + (1 - s) * ((r - 1) / Dv s r)
          * (2 + (2 + 4 / 3 * s - (3 / 2 - 13 / 14 * s)) * ((r - 1) / Dv s r)) := by
        have h1 : 0 ≤ (1 - s) * ((r - 1) / Dv s r) := mul_nonneg (by linarith) hω
        have h2 := mul_nonneg h1 (add_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hV hω))
        linarith
      have h1 := mul_nonneg hcoef hu0
      have h2 : 0 ≤ (2 * t + r) / (3 - u) * u ^ 2 :=
        mul_nonneg (div_nonneg (by linarith) h3u.le) (sq_nonneg u)
      linarith

end Scalar
end HiddenTarget
