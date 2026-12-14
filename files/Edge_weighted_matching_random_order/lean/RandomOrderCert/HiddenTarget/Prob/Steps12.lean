import RandomOrderCert.HiddenTarget.Prob.NoFlag
import RandomOrderCert.HiddenTarget.Prob.Counting

/-!
# Steps 1 and 2: two identities (Section 5.3)

Sums over the `k`-subsets replace the expectations over the uniformly random set `S_k`:

* `Alev P k = ∑_{|S| = k} E[f(S)]`, so that `M_k = Alev P k / C(n, k)`;
* `Blev P k = ∑_{|S| = k} E[(k/n - q(S)) f(S)]`, so that `(1 - k/n) H_k = Blev P k / C(n, k)`;
* `Zlev P k = ∑_{|S| = k} E[(k/n - q(S)) Y(S)]`.

`steps_identity` is eq. (5.6): `(n - 1)(1 - M_n) = ∑_k (n/k) E[(t - q) Y]`; the weight
`(n/k) / C(n, k)` of level `k` is `gam n (k - 1) = 1 / C(n-1, k-1)`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace HiddenTarget

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

section Defs

variable (P : (Fin n → α) → Fin n → ℝ)

/-- `∑_{|S| = k} E[f(S)]`. -/
noncomputable def Alev (k : ℕ) : ℝ := ∑ S ∈ lev n k, Ew P (f P S)

/-- `∑_{|S| = k} E[(k/n - q(S)) f(S)]`. -/
noncomputable def Blev (k : ℕ) : ℝ :=
  ∑ S ∈ lev n k, Ew P (fun x => ((k : ℝ) / n - qS P S x) * f P S x)

/-- `∑_{|S| = k} E[(k/n - q(S)) Y(S)]`. -/
noncomputable def Zlev (k : ℕ) : ℝ :=
  ∑ S ∈ lev n k, Ew P (fun x => ((k : ℝ) / n - qS P S x) * Yf P S x)

end Defs

variable {P : (Fin n → α) → Fin n → ℝ}

/-- Step 1, unnormalized: the expectation of the recursion (5.2) over the `(k+1)`-sets. -/
lemma step_one (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (k : ℕ) :
    ((k : ℝ) + 1) * rho n * Alev P (k + 1) = ((n : ℝ) - k) * rho n * Alev P k - Blev P k := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL : ((k : ℝ) + 1) * rho n * Alev P (k + 1)
      = ∑ S ∈ lev n (k + 1), ∑ j ∈ S, (Ew P (f P (S.erase j)) - Ej P j (f P (S.erase j))) := by
    rw [Alev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [mem_lev] at hS
    have hne : S.Nonempty := card_pos.mp (by omega)
    have h1 : ((k : ℝ) + 1) * rho n * Ew P (f P S)
        = Ew P (fun x => ∑ j ∈ S, (1 - posterior P S x j) * f P (S.erase j) x) := by
      rw [← Ew_const_mul]
      refine Ew_congr P fun x => ?_
      rw [← f_rec P hn hne x, hS]
      push_cast
      ring
    rw [h1, Ew_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← tower hpos hn (f_erase_meas P S j) j, ← Ew_sub]
    exact Ew_congr P fun x => by ring
  have hR : ∀ S ∈ lev n k, ∑ j ∈ univ \ S, (Ew P (f P S) - Ej P j (f P S))
      = ((n : ℝ) - k) * rho n * Ew P (f P S)
        - Ew P (fun x => ((k : ℝ) / n - qS P S x) * f P S x) := by
    intro S hS
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_compl_lev hS,
      sum_Ej_compl hpos hn (f_meas P S)]
    have h2 : Ew P (fun x => (1 - qS P S x) * f P S x)
        = (1 - (k : ℝ) / n) * Ew P (f P S)
          + Ew P (fun x => ((k : ℝ) / n - qS P S x) * f P S x) := by
      rw [← Ew_const_mul, ← Ew_add]
      exact Ew_congr P fun x => by ring
    rw [h2, rho]
    field_simp
    ring
  calc ((k : ℝ) + 1) * rho n * Alev P (k + 1)
      = ∑ S ∈ lev n (k + 1), ∑ j ∈ S, (Ew P (f P (S.erase j)) - Ej P j (f P (S.erase j))) := hL
    _ = ∑ S ∈ lev n k, ∑ j ∈ univ \ S, (Ew P (f P S) - Ej P j (f P S)) :=
        sum_lev_succ_erase k (fun S j => Ew P (f P S) - Ej P j (f P S))
    _ = ∑ S ∈ lev n k, (((n : ℝ) - k) * rho n * Ew P (f P S)
          - Ew P (fun x => ((k : ℝ) / n - qS P S x) * f P S x)) := Finset.sum_congr rfl hR
    _ = ((n : ℝ) - k) * rho n * Alev P k - Blev P k := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl

/-- The martingale property of `(t - q(S_k)) / (1 - t)`, in unnormalized form: adding one
further object `j ∉ S` to a `k`-set `S`. -/
lemma martingale_sum (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) {k : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ lev n k) {g : (Fin n → α) → ℝ} (hg : Meas S g) :
    ∑ j ∈ univ \ S, Ew P (fun x => (((k : ℝ) + 1) / n - qS P (insert j S) x) * g x)
      = ((n : ℝ) - k - 1) * Ew P (fun x => ((k : ℝ) / n - qS P S x) * g x) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ i ∈ S, Ej P i g := ⟨_, rfl⟩
  have h1 : ∑ j ∈ univ \ S, Ej P j g = Ew P g - Q := by
    have := Finset.sum_sdiff (subset_univ S) (f := fun j => Ej P j g)
    rw [sum_Ej] at this
    linarith
  have h2 : Ew P (fun x => qS P S x * g x) = Q := by
    rw [hQ]
    exact (sum_Ej_mem hpos hn hg (S' := S)).symm
  have h3 : ∀ j ∈ univ \ S,
      Ew P (fun x => (((k : ℝ) + 1) / n - qS P (insert j S) x) * g x)
        = ((k : ℝ) + 1) / n * Ew P g - Ej P j g - Q := by
    intro j hj
    have hjS : j ∉ S := (mem_sdiff.mp hj).2
    have h4 : Ew P (fun x => qS P (insert j S) x * g x) = Ej P j g + Q := by
      have := sum_Ej_mem hpos hn (hg.mono (subset_insert j S)) (S' := insert j S)
      rw [Finset.sum_insert hjS, ← hQ] at this
      exact this.symm
    have h5 : Ew P (fun x => (((k : ℝ) + 1) / n - qS P (insert j S) x) * g x)
        = ((k : ℝ) + 1) / n * Ew P g - Ew P (fun x => qS P (insert j S) x * g x) := by
      rw [← Ew_const_mul, ← Ew_sub]
      exact Ew_congr P fun x => by ring
    rw [h5, h4]
    ring
  have h6 : Ew P (fun x => ((k : ℝ) / n - qS P S x) * g x) = (k : ℝ) / n * Ew P g - Q := by
    rw [← h2, ← Ew_const_mul, ← Ew_sub]
    exact Ew_congr P fun x => by ring
  rw [Finset.sum_congr rfl h3, h6]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_compl_lev hS, h1]
  field_simp
  ring

/-- Step 2, unnormalized. -/
lemma step_two (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (k : ℕ) :
    Zlev P (k + 1) = ((k : ℝ) + 1) * Blev P (k + 1) - ((n : ℝ) - k - 1) * Blev P k := by
  have hZ : Zlev P (k + 1) = ∑ S ∈ lev n (k + 1),
      (((k : ℝ) + 1) * Ew P (fun x => (((k : ℝ) + 1) / n - qS P S x) * f P S x)
        - ∑ j ∈ S, Ew P (fun x =>
            (((k : ℝ) + 1) / n - qS P (insert j (S.erase j)) x) * f P (S.erase j) x)) := by
    rw [Zlev]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [mem_lev] at hS
    rw [← Ew_const_mul, ← Ew_sum, ← Ew_sub]
    refine Ew_congr P fun x => ?_
    have hsum : ∑ j ∈ S, (((k : ℝ) + 1) / n - qS P (insert j (S.erase j)) x) * f P (S.erase j) x
        = ∑ j ∈ S, (((k : ℝ) + 1) / n - qS P S x) * f P (S.erase j) x :=
      Finset.sum_congr rfl fun j hj => by rw [insert_erase hj]
    rw [hsum, Yf_eq_card_mul_sub, hS, ← Finset.mul_sum]
    push_cast
    ring
  have hDC : ∑ S ∈ lev n (k + 1), ∑ j ∈ S, Ew P (fun x =>
        (((k : ℝ) + 1) / n - qS P (insert j (S.erase j)) x) * f P (S.erase j) x)
      = ∑ S ∈ lev n k, ∑ j ∈ univ \ S,
          Ew P (fun x => (((k : ℝ) + 1) / n - qS P (insert j S) x) * f P S x) :=
    sum_lev_succ_erase k
      (fun S j => Ew P (fun x => (((k : ℝ) + 1) / n - qS P (insert j S) x) * f P S x))
  have hM : ∑ S ∈ lev n k, ∑ j ∈ univ \ S,
        Ew P (fun x => (((k : ℝ) + 1) / n - qS P (insert j S) x) * f P S x)
      = ((n : ℝ) - k - 1) * Blev P k := by
    rw [Blev, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS => martingale_sum hpos hn hS (f_meas P S)
  have hB : ∑ S ∈ lev n (k + 1), Ew P (fun x => (((k : ℝ) + 1) / n - qS P S x) * f P S x)
      = Blev P (k + 1) := by
    simp only [Blev, Nat.cast_add, Nat.cast_one]
  rw [hZ, Finset.sum_sub_distrib, ← Finset.mul_sum, hB, hDC, hM]

/-- Steps 1 and 2 combined, eq. (5.6). -/
theorem steps_identity (hpos : ∀ x j, 0 < P x j) (hP1 : ∑ x, ∑ j, P x j = 1) (hn : 2 ≤ n) :
    ((n : ℝ) - 1) * (1 - Ew P (f P univ)) = ∑ k ∈ range n, gam n k * Zlev P (k + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB0 : Blev P 0 = 0 := by
    simp [Blev, lev_zero, Ew]
  have hBn : Blev P n = 0 := by
    rw [Blev, lev_self, Finset.sum_singleton]
    have : ∀ x, ((n : ℝ) / n - qS P univ x) * f P univ x = 0 := fun x => by
      rw [qS_univ hpos hn x, div_self hn0, sub_self, zero_mul]
    simp only [this, Ew, mul_zero, Finset.sum_const_zero]
  have hA0 : Alev P 0 = 1 := by
    rw [Alev, lev_zero, Finset.sum_singleton]
    simp only [f_empty, Ew, mul_one, wt]
    exact hP1
  have hAn : Alev P n = Ew P (f P univ) := by
    rw [Alev, lev_self, Finset.sum_singleton]
  have h1 : ∀ k ∈ range n, gam n k * Blev P k
      = ((n : ℝ) - 1) * (ebin n k * Alev P k - ebin n (k + 1) * Alev P (k + 1)) := by
    intro k hk
    rw [mem_range] at hk
    have hs1 := step_one hpos hn k
    have he := ebin_succ hk
    have hg := gam_eq hk
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hB : Blev P k
        = ((n : ℝ) - k) * rho n * Alev P k - ((k : ℝ) + 1) * rho n * Alev P (k + 1) := by
      linarith
    have hE : ebin n k = ebin n (k + 1) * ((n : ℝ) - k) / ((k : ℝ) + 1) := by
      field_simp
      linarith
    rw [hB, hE, hg, rho]
    field_simp
  have h2 : ∀ k ∈ range n, gam n k * Zlev P (k + 1)
      = ((n : ℝ) * ebin n (k + 1) * Blev P (k + 1) - (n : ℝ) * ebin n k * Blev P k)
        + gam n k * Blev P k := by
    intro k hk
    rw [mem_range] at hk
    have he := ebin_succ hk
    have hg := gam_eq hk
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hE : ebin n k = ebin n (k + 1) * ((n : ℝ) - k) / ((k : ℝ) + 1) := by
      field_simp
      linarith
    rw [step_two hpos hn k, hg, hE]
    field_simp
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun k => (n : ℝ) * ebin n k * Blev P k), Finset.sum_congr rfl h1,
    ← Finset.mul_sum, Finset.sum_range_sub' (fun k => ebin n k * Alev P k)]
  simp only [hB0, hBn, ebin_zero, ebin_self, hA0, hAn]
  ring

end HiddenTarget
