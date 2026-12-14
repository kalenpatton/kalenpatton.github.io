import RandomOrderCert.HiddenTarget.Prob.Pointwise

/-!
# The hidden-target lemma for positive laws (end of Section 5.5)

For a law with `P x j > 0` everywhere and `n ≥ 2`, combine the identity of Steps 1 and 2
(`steps_identity`), the chain of the potential (`potential_chain`) and the reduction to one
object (`pointwise_level`): `(n - 1)(1 - M_n) = ∑_k γ_k Z_k ≥ ∑_k γ_k E[f B_k] ≥ 0`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace HiddenTarget

open Scalar

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {P : (Fin n → α) → Fin n → ℝ}

/-- The reduction to one object, summed over the `(k+1)`-sets and the data. -/
lemma level_le (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (k : ℕ) (hk : k < n) :
    TC P (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n) k
        + (((k + 1 : ℕ) : ℝ) / n) ^ 2 * Talpha P (((k + 1 : ℕ) : ℝ) / n) (k + 1)
      ≤ Zlev P (k + 1) := by
  have hP : ∀ x j, 0 ≤ P x j := fun x j => (hpos x j).le
  unfold TC Talpha Zlev
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S hS => ?_
  rw [← Ew_const_mul, ← Ew_add]
  refine Ew_mono hP fun x => ?_
  have h := pointwise_level hpos hn k hk hS x
  have e : f P S x * ∑ j ∈ S, posterior P S x j
          * Ck (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n) (rr P S j x) (Lf P S x)
        + (((k + 1 : ℕ) : ℝ) / n) ^ 2 * ((1 - qS P S x)
          * (f P S x * alpha (((k + 1 : ℕ) : ℝ) / n) (Lf P S x / (((k + 1 : ℕ) : ℝ) / n))))
      = f P S x * ((((k + 1 : ℕ) : ℝ) / n) ^ 2 * (1 - qS P S x)
          * alpha (((k + 1 : ℕ) : ℝ) / n) (Lf P S x / (((k + 1 : ℕ) : ℝ) / n))
        + ∑ j ∈ S, posterior P S x j
            * Ck (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n) (rr P S j x) (Lf P S x)) := by
    ring
  calc _ = _ := e
    _ ≤ _ := h

/-- `M_n = E[f([n])] ≤ 1`. -/
theorem Ew_f_univ_le_one (hpos : ∀ x j, 0 < P x j) (hP1 : ∑ x, ∑ j, P x j = 1) (hn : 2 ≤ n) :
    Ew P (f P univ) ≤ 1 := by
  have h1 := steps_identity hpos hP1 hn
  have h2 := potential_chain hpos hn
  have h3 : ∑ k ∈ range n, gam n k *
        (TC P (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n) k
          + (((k + 1 : ℕ) : ℝ) / n) ^ 2 * Talpha P (((k + 1 : ℕ) : ℝ) / n) (k + 1))
      ≤ ∑ k ∈ range n, gam n k * Zlev P (k + 1) :=
    Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (level_le hpos hn k (mem_range.mp hk)) (gam_nonneg n k)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  by_contra hcon
  have : ((n : ℝ) - 1) * (1 - Ew P (f P univ)) < 0 :=
    mul_neg_of_pos_of_neg hn1 (by linarith [not_le.mp hcon])
  linarith

/-- The hidden-target lemma for a law that is positive everywhere. -/
theorem hidden_target_pos (hpos : ∀ x j, 0 < P x j) (hP1 : ∑ x, ∑ j, P x j = 1) (hn : 2 ≤ n) :
    noFlagProb P ≤ (1 - 1 / (n : ℝ)) ^ n := by
  rw [noFlagProb_eq P hn]
  have h := Ew_f_univ_le_one hpos hP1 hn
  have hρ : 0 ≤ rho n ^ n := pow_nonneg (rho_pos hn).le n
  calc rho n ^ n * Ew P (f P univ) ≤ rho n ^ n * 1 := mul_le_mul_of_nonneg_left h hρ
    _ = (1 - 1 / (n : ℝ)) ^ n := by rw [mul_one, rho]

end HiddenTarget
