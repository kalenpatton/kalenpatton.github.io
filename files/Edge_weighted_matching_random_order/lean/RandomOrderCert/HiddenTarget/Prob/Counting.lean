import Mathlib

/-!
# Double counting over the `k`-subsets of `Fin n`, and binomial weights

`lev n k` is the family of `k`-subsets.  Deleting a uniformly random element of a uniformly
random `(k+1)`-set gives a uniformly random `k`-set; the unnormalized form of this fact is
`sum_lev_succ_erase`.
-/

open Finset

namespace HiddenTarget

variable {n : ℕ}

/-- The `k`-subsets of `Fin n`. -/
def lev (n k : ℕ) : Finset (Finset (Fin n)) := powersetCard k univ

lemma mem_lev {k : ℕ} {S : Finset (Fin n)} : S ∈ lev n k ↔ S.card = k := by
  simp [lev, mem_powersetCard]

lemma lev_zero : lev n 0 = {∅} := by simp [lev]

lemma lev_self : lev n n = {univ} := by
  have := powersetCard_self (univ : Finset (Fin n))
  rwa [Finset.card_univ, Fintype.card_fin] at this

lemma le_of_mem_lev {k : ℕ} {S : Finset (Fin n)} (hS : S ∈ lev n k) : k ≤ n := by
  rw [mem_lev] at hS
  have := Finset.card_le_univ S
  rw [Fintype.card_fin] at this
  omega

lemma card_compl_lev {k : ℕ} {S : Finset (Fin n)} (hS : S ∈ lev n k) :
    ((univ \ S).card : ℝ) = (n : ℝ) - k := by
  have hk := le_of_mem_lev hS
  rw [mem_lev] at hS
  rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin, hS, Nat.cast_sub hk]

/-- Pairs `(S, j)` with `|S| = k + 1` and `j ∈ S` correspond to pairs `(S', j)` with `|S'| = k`
and `j ∉ S'`, via `S' = S \ {j}`. -/
lemma sum_lev_succ_erase (k : ℕ) (F : Finset (Fin n) → Fin n → ℝ) :
    ∑ S ∈ lev n (k + 1), ∑ j ∈ S, F (S.erase j) j = ∑ S ∈ lev n k, ∑ j ∈ univ \ S, F S j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun p => ⟨insert p.2 p.1, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, j⟩ h
    simp only [mem_sigma, mem_lev] at h ⊢
    exact ⟨by rw [card_erase_of_mem h.2, h.1]; rfl, by simp⟩
  · rintro ⟨S, j⟩ h
    simp only [mem_sigma, mem_lev, mem_sdiff, mem_univ, true_and] at h ⊢
    exact ⟨by rw [card_insert_of_notMem h.2, h.1], mem_insert_self _ _⟩
  · rintro ⟨S, j⟩ h
    simp only [mem_sigma, mem_lev] at h
    simp [insert_erase h.2]
  · rintro ⟨S, j⟩ h
    simp only [mem_sigma, mem_lev, mem_sdiff, mem_univ, true_and] at h
    simp [erase_insert h.2]
  · rintro ⟨S, j⟩ _
    rfl

/-- Each `k`-set arises from `n - k` pairs `(S, j)`. -/
lemma sum_lev_succ_erase_const (k : ℕ) (F : Finset (Fin n) → ℝ) :
    ∑ S ∈ lev n (k + 1), ∑ j ∈ S, F (S.erase j) = ((n : ℝ) - k) * ∑ S ∈ lev n k, F S := by
  rw [sum_lev_succ_erase k (fun S _ => F S), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_compl_lev hS]

/-- Deleting a second element `J ≠ j`. -/
lemma sum_lev_succ_erase_erase (k : ℕ) (G : Finset (Fin n) → Fin n → ℝ) :
    ∑ S ∈ lev n (k + 1), ∑ j ∈ S, ∑ J ∈ S.erase j, G (S.erase J) j
      = ((n : ℝ) - k) * ∑ S ∈ lev n k, ∑ j ∈ S, G S j := by
  rw [← sum_lev_succ_erase_const k (fun S => ∑ j ∈ S, G S j)]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact Finset.sum_comm' fun j J => by
    simp only [mem_erase]
    exact ⟨fun ⟨hj, hJj, hJ⟩ => ⟨⟨fun h => hJj h.symm, hj⟩, hJ⟩,
      fun ⟨⟨hjJ, hj⟩, hJ⟩ => ⟨hj, fun h => hjJ h.symm, hJ⟩⟩

/-! ## Binomial weights -/

/-- `1 / C(n, k)`: the weight that turns a sum over `k`-sets into an average. -/
noncomputable def ebin (n k : ℕ) : ℝ := 1 / (n.choose k : ℝ)

/-- `1 / C(n-1, k)`: the weight of level `k + 1` in the experiment of Section 5.2. -/
noncomputable def gam (n k : ℕ) : ℝ := 1 / ((n - 1).choose k : ℝ)

lemma ebin_zero : ebin n 0 = 1 := by simp [ebin]

lemma ebin_self : ebin n n = 1 := by simp [ebin]

lemma gam_nonneg (n k : ℕ) : 0 ≤ gam n k := by
  unfold gam
  positivity

lemma ebin_succ {k : ℕ} (hk : k < n) : ebin n (k + 1) * ((n : ℝ) - k) = ebin n k * (k + 1) := by
  have h := Nat.choose_succ_right_eq n k
  have h' : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * ((n : ℝ) - k) := by
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast [Nat.cast_sub hk.le] at this
    exact this
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have hC' : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
  rw [ebin, ebin]
  field_simp
  linarith

lemma gam_eq {k : ℕ} (hk : k < n) : gam n k = n * ebin n (k + 1) / (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq m k
  have h' : ((m : ℝ) + 1) * m.choose k = (m + 1).choose (k + 1) * ((k : ℝ) + 1) := by
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    exact this
  have hC : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hC' : (0 : ℝ) < (m + 1).choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [gam, ebin, Nat.add_sub_cancel]
  push_cast
  field_simp
  linarith

lemma gam_succ {k : ℕ} (hk : k + 1 < n) :
    gam n (k + 1) * ((n : ℝ) - (k + 1)) = gam n k * (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hkm : k ≤ m := by omega
  have h := Nat.choose_succ_right_eq m k
  have h' : (m.choose (k + 1) : ℝ) * (k + 1) = m.choose k * ((m : ℝ) - k) := by
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast [Nat.cast_sub hkm] at this
    exact this
  have hC : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm
  have hC' : (0 : ℝ) < m.choose (k + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [gam, gam, Nat.add_sub_cancel]
  push_cast
  field_simp
  linarith

end HiddenTarget
