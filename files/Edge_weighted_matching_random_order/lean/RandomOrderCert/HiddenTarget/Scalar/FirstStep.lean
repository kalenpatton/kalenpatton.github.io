import RandomOrderCert.HiddenTarget.Scalar.Young

/-!
# The scalar inequality for `k = 1` (Appendix B, "The first step")

Here `s = 0`, `t = 1/n ≤ 1/2`, and `r = (1 - t) / (1 - q)`.
-/

namespace HiddenTarget
namespace Scalar

/-- The common shape of `R_1` on both sides: with `E` the denominator coming from `α_t`
and `F = D_t(r)`. -/
lemma first_step_identity (t r q E F a : ℝ) (hr : r ≠ 0) (hE : E ≠ 0) (hF : F ≠ 0)
    (hq : q = (t + r - 1) / r) (ha : a = (1 - r) ^ 2 * (E - (t + r - 1)) / E) :
    (t - q) * (1 - r) - (1 - q) * a - q * ((1 - t) * ((r - 1) ^ 2 / F))
      = (1 - t) * (1 - r) ^ 2 * (t + r - 1) / r * (1 / E - 1 / F) := by
  subst hq ha
  field_simp
  ring

/-- Lemma 5.4 for `k = 1`. -/
theorem Rk_one {t q r : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hq0 : 0 < q) (hq1 : q < 1)
    (hr : r = (1 - t) / (1 - q)) : 0 ≤ Rk t 0 q r := by
  have h1q : 0 < 1 - q := by linarith
  have hr0 : 0 < r := by rw [hr]; apply div_pos <;> linarith
  have hqr : q * r = t + r - 1 := by
    rw [hr]; field_simp; ring
  have hq : q = (t + r - 1) / r := by
    rw [← hqr]; field_simp
  have hrt : 1 - t < r := by nlinarith
  have hu : 1 - q * r / t = (1 - r) / t := by
    rw [hqr]; field_simp; ring
  have htu : t * ((1 - r) / t) = 1 - r := by field_simp
  -- unfold `R_1`
  have hR : Rk t 0 q r
      = (t - q) * (1 - r) - (1 - q) * (t ^ 2 * alpha t ((1 - r) / t))
          - q * ((1 - t) * psi t r) := by
    simp only [Rk, Ck, Delta, lam]
    rw [hu, htu]
    field_simp
    ring
  rw [hR]
  have hv0 : (0 : ℝ) ≤ t := ht0.le
  have hv1 : t ≤ 1 := by linarith
  have hF : 0 < Dv t r := Dv_pos hv0 hv1
  have hpre : 0 ≤ (1 - t) * (1 - r) ^ 2 * (t + r - 1) / r := by
    apply div_nonneg _ hr0.le
    apply mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  rcases le_or_gt r 1 with h | h
  · -- `r ≤ 1`: `u ≥ 0`, `b = 1/3`
    have hE : 0 < 3 * t + r - 1 := by linarith
    have hu0 : 0 ≤ (1 - r) / t := div_nonneg (by linarith) ht0.le
    have hα : t ^ 2 * alpha t ((1 - r) / t)
        = (1 - r) ^ 2 * ((3 * t + r - 1) - (t + r - 1)) / (3 * t + r - 1) := by
      rw [alpha_of_nonneg hu0]
      have h3 : 3 - (1 - r) / t = (3 * t + r - 1) / t := by field_simp; ring
      rw [h3]
      field_simp
      ring
    rw [psi, first_step_identity t r q (3 * t + r - 1) (Dv t r) _ hr0.ne' hE.ne' hF.ne' hq hα]
    apply mul_nonneg hpre
    rw [Dv_of_le h, sub_nonneg]
    apply one_div_le_one_div_of_le hE
    linarith
  · -- `r > 1`: `u < 0`, `b = t / (κ + t)`
    have hE : 0 < kap + t + r - 1 := by have := kap_pos; linarith
    have hu0 : (1 - r) / t < 0 := div_neg_of_neg_of_pos (by linarith) ht0
    have hα : t ^ 2 * alpha t ((1 - r) / t)
        = (1 - r) ^ 2 * ((kap + t + r - 1) - (t + r - 1)) / (kap + t + r - 1) := by
      rw [alpha_of_neg hu0]
      have h3 : kap + t - t * ((1 - r) / t) = kap + t + r - 1 := by field_simp; ring
      rw [h3]
      field_simp
      ring
    rw [psi, first_step_identity t r q (kap + t + r - 1) (Dv t r) _ hr0.ne' hE.ne' hF.ne' hq hα]
    apply mul_nonneg hpre
    rw [Dv_of_gt h, sub_nonneg]
    apply one_div_le_one_div_of_le hE
    rw [kap]
    nlinarith

end Scalar
end HiddenTarget
