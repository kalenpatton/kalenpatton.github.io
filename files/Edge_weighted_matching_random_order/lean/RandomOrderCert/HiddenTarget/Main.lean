import RandomOrderCert.HiddenTarget.Prob.Perturb

/-!
# The hidden-target lemma (Lemma 1.5)

`HiddenTarget.hidden_target`: for every joint law `P` of the data `X : Fin n → α` and of the
target `T : Fin n`, the probability that no flag is raised is at most `(1 - 1/n)^n`.

The statement uses only the definitions of `RandomOrderCert/HiddenTarget/Defs.lean`.
-/

open Finset

namespace HiddenTarget

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The case of one object: its posterior is `1` whenever its data has positive probability,
so the flag is always raised. -/
lemma noFlagProb_one (P : (Fin 1 → α) → Fin 1 → ℝ) (hP : ∀ x j, 0 ≤ P x j) :
    noFlagProb P = 0 := by
  unfold noFlagProb
  have h : ∀ σ : Equiv.Perm (Fin 1), ∀ x : Fin 1 → α,
      (∑ j, P x j) * ∏ k : Fin 1, (1 - posterior P (revealed σ k) x (σ k)) = 0 := by
    intro σ x
    rw [Fin.sum_univ_one, Fin.prod_univ_one]
    have hσ : σ 0 = 0 := Subsingleton.elim _ _
    rw [hσ, posterior, Fin.sum_univ_one]
    by_cases hj : joint P (revealed σ 0) x 0 = 0
    · have hle : P x 0 ≤ joint P (revealed σ 0) x 0 :=
        Finset.single_le_sum (f := fun y => P y 0) (fun y _ => hP y 0)
          (self_mem_cylinder (revealed σ 0) x)
      have h0 : P x 0 = 0 := le_antisymm (hj ▸ hle) (hP x 0)
      rw [h0, zero_mul]
    · rw [div_self hj, sub_self, mul_zero]
  simp only [h, Finset.sum_const_zero, zero_div]

/-- **The hidden-target lemma.**  For `n` objects with data in a finite type `α` and an
arbitrary joint law `P` of the data and of the target, the probability that no flag is raised
when the objects are revealed in uniformly random order is at most `(1 - 1/n)^n`. -/
theorem hidden_target {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : (Fin n → α) → Fin n → ℝ) (hP : ∀ x j, 0 ≤ P x j) (hP1 : ∑ x, ∑ j, P x j = 1) :
    noFlagProb P ≤ (1 - 1 / (n : ℝ)) ^ n := by
  obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · simp at hP1
  · rw [noFlagProb_one P hP]
    simp
  · exact hidden_target_of_two_le hP hP1 hn

end HiddenTarget
