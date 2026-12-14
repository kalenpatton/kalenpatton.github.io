import RandomOrderCert.HiddenTarget.Defs

/-!
# The posterior given the ordered prefix

Lemma 1.5 of the paper conditions on everything the observer has seen:

  `p_k = Pr[T = π_k | π_1, X_{π_1}, …, π_k, X_{π_k}]`.

`orderedPosterior` (defined in `Defs.lean`) is this conditional probability, computed in the
product space of the uniformly random order `π` and of `(X, T)` with law `P`.  Because `π` is
independent of `(X, T)`, it equals the posterior `Pr[T = j | X_S = x_S]` given the data of the
set `S = {π_1, …, π_k}` of revealed objects (`orderedPosterior_eq`), which is the quantity
used in `HiddenTarget.noFlagProb`.
-/

open Finset

namespace HiddenTarget

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

lemma prefixEvent_iff (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → α)
    (τ : Equiv.Perm (Fin n)) (y : Fin n → α) :
    prefixEvent σ k x τ y ↔ (∀ i ≤ k, τ i = σ i) ∧ y ∈ cylinder (revealed σ k) x := by
  simp only [prefixEvent, cylinder, revealed, mem_filter, mem_univ, true_and, mem_image, mem_Iic]
  constructor
  · intro h
    refine ⟨fun i hi => (h i hi).1, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    have h' := h i hi
    rw [h'.1] at h'
    exact h'.2
  · rintro ⟨h1, h2⟩ i hi
    refine ⟨h1 i hi, ?_⟩
    rw [h1 i hi]
    exact h2 (σ i) ⟨i, hi, rfl⟩

lemma sum_prefix (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → α)
    (f : (Fin n → α) → ℝ) :
    (∑ τ : Equiv.Perm (Fin n), ∑ y : Fin n → α, if prefixEvent σ k x τ y then f y else 0)
      = ((univ.filter fun τ : Equiv.Perm (Fin n) => ∀ i ≤ k, τ i = σ i).card : ℝ)
        * ∑ y ∈ cylinder (revealed σ k) x, f y := by
  have h1 : ∀ τ : Equiv.Perm (Fin n),
      (∑ y : Fin n → α, if prefixEvent σ k x τ y then f y else 0)
        = if (∀ i ≤ k, τ i = σ i) then ∑ y ∈ cylinder (revealed σ k) x, f y else 0 := by
    intro τ
    by_cases hτ : ∀ i ≤ k, τ i = σ i
    · rw [ite_eq_left hτ, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [mem_filter, mem_univ, true_and]
      rw [prefixEvent_iff]
      exact and_iff_right hτ
    · rw [ite_eq_right hτ]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [ite_eq_right]
      exact fun h => hτ ((prefixEvent_iff σ k x τ y).mp h).1
  simp only [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- The posterior given the ordered prefix is the posterior given the data of the revealed
set. -/
theorem orderedPosterior_eq (P : (Fin n → α) → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (k : Fin n) (x : Fin n → α) (j : Fin n) :
    orderedPosterior P σ k x j = posterior P (revealed σ k) x j := by
  have hc : ((univ.filter fun τ : Equiv.Perm (Fin n) => ∀ i ≤ k, τ i = σ i).card : ℝ) ≠ 0 := by
    have : 0 < (univ.filter fun τ : Equiv.Perm (Fin n) => ∀ i ≤ k, τ i = σ i).card :=
      Finset.card_pos.mpr ⟨σ, by simp⟩
    exact_mod_cast this.ne'
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  unfold orderedPosterior posterior joint
  rw [sum_prefix σ k x fun y => P y j / (n.factorial : ℝ),
    sum_prefix σ k x fun y => (∑ i, P y i) / (n.factorial : ℝ),
    mul_div_mul_left _ _ hc, ← Finset.sum_div, ← Finset.sum_div,
    div_div_div_cancel_right₀ hn, Finset.sum_comm]

/-- `noFlagProb` in terms of the posterior given the ordered prefix, as in the statement of
Lemma 1.5. -/
theorem noFlagProb_eq_ordered (P : (Fin n → α) → Fin n → ℝ) :
    noFlagProb P
      = (∑ σ : Equiv.Perm (Fin n), ∑ x : Fin n → α,
          (∑ j, P x j) * ∏ k : Fin n, (1 - orderedPosterior P σ k x (σ k)))
        / (n.factorial : ℝ) := by
  unfold noFlagProb
  simp only [orderedPosterior_eq]

end HiddenTarget
