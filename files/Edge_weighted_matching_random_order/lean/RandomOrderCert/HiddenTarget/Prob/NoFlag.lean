import RandomOrderCert.HiddenTarget.Prob.Basic
import RandomOrderCert.HiddenTarget.Prob.Order

/-!
# The normalized no-flag probability `f(S)` (Section 5.1)

`f P S x` is the probability that no flag is raised while the objects of `S` are revealed in
a uniformly random order, given the data `x`, divided by `(1 - 1/n)^|S|`.  It is defined by
the recursion (5.2) on the last object revealed; `noFlagProb_eq` identifies the quantity of
the lemma with `(1 - 1/n)^n E[f(univ)]`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace HiddenTarget

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- `ρ = 1 - 1/n`. -/
noncomputable def rho (n : ℕ) : ℝ := 1 - 1 / (n : ℝ)

lemma rho_pos (hn : 2 ≤ n) : 0 < rho n := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [rho, sub_pos, div_lt_one (by linarith)]
  linarith

/-- The recursion (5.2); the first argument is the cardinality of `S`. -/
noncomputable def fN (P : (Fin n → α) → Fin n → ℝ) : ℕ → Finset (Fin n) → (Fin n → α) → ℝ
  | 0, _, _ => 1
  | k + 1, S, x =>
      (∑ j ∈ S, (1 - posterior P S x j) * fN P k (S.erase j) x) / ((k + 1 : ℝ) * rho n)

/-- The normalized no-flag probability `f(S)`, as a function of the data. -/
noncomputable def f (P : (Fin n → α) → Fin n → ℝ) (S : Finset (Fin n)) (x : Fin n → α) : ℝ :=
  fN P S.card S x

/-- `Y(S) = ∑_{j ∈ S} (f(S) - f(S \ j))`, eq. (5.3). -/
noncomputable def Yf (P : (Fin n → α) → Fin n → ℝ) (S : Finset (Fin n)) (x : Fin n → α) : ℝ :=
  ∑ j ∈ S, (f P S x - f P (S.erase j) x)

/-- The deletion ratio `r_j(S) = f(S \ j) / f(S)`. -/
noncomputable def rr (P : (Fin n → α) → Fin n → ℝ) (S : Finset (Fin n)) (j : Fin n)
    (x : Fin n → α) : ℝ :=
  f P (S.erase j) x / f P S x

/-- `L(S) = Y(S) / f(S)`, eq. (5.3). -/
noncomputable def Lf (P : (Fin n → α) → Fin n → ℝ) (S : Finset (Fin n)) (x : Fin n → α) : ℝ :=
  Yf P S x / f P S x

section General

variable (P : (Fin n → α) → Fin n → ℝ)

lemma fN_eq_ordSum (x : Fin n → α) : ∀ (k : ℕ) (S : Finset (Fin n)),
    fN P k S x = ordSum (fun S j => 1 - posterior P S x j) k S
      / ((k.factorial : ℝ) * rho n ^ k) := by
  intro k
  induction k with
  | zero => intro S; simp [fN, ordSum]
  | succ k ih =>
    intro S
    have h1 : ∑ j ∈ S, (1 - posterior P S x j) * fN P k (S.erase j) x
        = (∑ j ∈ S, (1 - posterior P S x j)
              * ordSum (fun S j => 1 - posterior P S x j) k (S.erase j))
            / ((k.factorial : ℝ) * rho n ^ k) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih (S.erase j)]
      ring
    show (∑ j ∈ S, (1 - posterior P S x j) * fN P k (S.erase j) x) / ((k + 1 : ℝ) * rho n)
      = (∑ j ∈ S, (1 - posterior P S x j)
              * ordSum (fun S j => 1 - posterior P S x j) k (S.erase j))
          / (((k + 1).factorial : ℝ) * rho n ^ (k + 1))
    rw [h1, div_div]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    ring

/-- The quantity of the lemma, expressed through `f`. -/
theorem noFlagProb_eq (hn : 2 ≤ n) : noFlagProb P = rho n ^ n * Ew P (f P univ) := by
  unfold noFlagProb
  rw [Finset.sum_comm]
  have h : ∀ x : Fin n → α,
      ∑ σ : Equiv.Perm (Fin n),
          (∑ j, P x j) * ∏ k : Fin n, (1 - posterior P (revealed σ k) x (σ k))
        = wt P x * ordSum (fun S j => 1 - posterior P S x j) n univ := by
    intro x
    rw [← Finset.mul_sum]
    exact congrArg (fun z => wt P x * z)
      (perm_sum_eq_ordSum (fun S j => 1 - posterior P S x j))
  have h1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : rho n ^ n ≠ 0 := (pow_pos (rho_pos hn) n).ne'
  have hf : ∀ x : Fin n → α, ordSum (fun S j => 1 - posterior P S x j) n univ
      = (n.factorial : ℝ) * rho n ^ n * f P univ x := by
    intro x
    rw [f, Finset.card_univ, Fintype.card_fin, fN_eq_ordSum]
    field_simp
  simp only [h, hf, Ew]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp

@[simp] lemma f_empty (x : Fin n → α) : f P ∅ x = 1 := by simp [f, fN]

/-- The recursion (5.2): `k ρ f(S) = ∑_{j ∈ S} (1 - p_j(S)) f(S \ j)`. -/
lemma f_rec (hn : 2 ≤ n) {S : Finset (Fin n)} (hS : S.Nonempty) (x : Fin n → α) :
    (S.card : ℝ) * rho n * f P S x
      = ∑ j ∈ S, (1 - posterior P S x j) * f P (S.erase j) x := by
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hS)
  have h1 : f P S x
      = (∑ j ∈ S, (1 - posterior P S x j) * fN P k (S.erase j) x) / ((k + 1 : ℝ) * rho n) := by
    rw [f, hk]
    rfl
  have h2 : ∑ j ∈ S, (1 - posterior P S x j) * f P (S.erase j) x
      = ∑ j ∈ S, (1 - posterior P S x j) * fN P k (S.erase j) x := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [f, Finset.card_erase_of_mem hj, hk]
    rfl
  rw [h1, h2, hk]
  have := (rho_pos hn).ne'
  push_cast
  field_simp

lemma fN_meas : ∀ (k : ℕ) (S : Finset (Fin n)), Meas S (fN P k S) := by
  intro k
  induction k with
  | zero => intro S; exact fun _ _ _ => rfl
  | succ k ih =>
    intro S
    have : Meas S (fun x =>
        (∑ j ∈ S, (1 - posterior P S x j) * fN P k (S.erase j) x) / ((k + 1 : ℝ) * rho n)) := by
      refine Meas.div ?_ (Meas.const _)
      refine Meas.sum S fun j _ => ?_
      exact ((Meas.const 1).sub (posterior_meas P S j)).mul
        ((ih (S.erase j)).mono (Finset.erase_subset j S))
    exact this

lemma f_meas (S : Finset (Fin n)) : Meas S (f P S) := fN_meas P _ S

lemma f_erase_meas (S : Finset (Fin n)) (j : Fin n) : Meas S (f P (S.erase j)) :=
  (f_meas P (S.erase j)).mono (Finset.erase_subset j S)

lemma Yf_meas (S : Finset (Fin n)) : Meas S (Yf P S) :=
  Meas.sum S fun j _ => (f_meas P S).sub (f_erase_meas P S j)

lemma rr_meas (S : Finset (Fin n)) (j : Fin n) : Meas S (rr P S j) :=
  (f_erase_meas P S j).div (f_meas P S)

lemma Lf_meas (S : Finset (Fin n)) : Meas S (Lf P S) :=
  (Yf_meas P S).div (f_meas P S)

@[simp] lemma Yf_empty (x : Fin n → α) : Yf P ∅ x = 0 := by simp [Yf]

lemma Yf_eq_card_mul_sub (S : Finset (Fin n)) (x : Fin n → α) :
    Yf P S x = S.card * f P S x - ∑ j ∈ S, f P (S.erase j) x := by
  simp [Yf, Finset.sum_sub_distrib]

end General

section Pos

variable {P : (Fin n → α) → Fin n → ℝ}

lemma fN_pos (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (x : Fin n → α) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k → 0 < fN P k S x := by
  intro k
  induction k with
  | zero => intro S _; simp [fN]
  | succ k ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    show 0 < (∑ j ∈ S, (1 - posterior P S x j) * fN P k (S.erase j) x) / ((k + 1 : ℝ) * rho n)
    apply div_pos
    · apply Finset.sum_pos _ hne
      intro j hj
      apply mul_pos
      · linarith [posterior_lt_one hpos hn S x j]
      · exact ih _ (by rw [Finset.card_erase_of_mem hj, hS]; rfl)
    · have := rho_pos hn
      positivity

lemma f_pos (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (S : Finset (Fin n)) (x : Fin n → α) :
    0 < f P S x :=
  fN_pos hpos hn x _ S rfl

lemma rr_pos (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (S : Finset (Fin n)) (j : Fin n)
    (x : Fin n → α) : 0 < rr P S j x :=
  div_pos (f_pos hpos hn _ x) (f_pos hpos hn S x)

lemma f_mul_rr (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (S : Finset (Fin n)) (j : Fin n)
    (x : Fin n → α) : f P S x * rr P S j x = f P (S.erase j) x := by
  have := (f_pos hpos hn S x).ne'
  rw [rr]
  field_simp

lemma f_mul_Lf (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (S : Finset (Fin n))
    (x : Fin n → α) : f P S x * Lf P S x = Yf P S x := by
  have := (f_pos hpos hn S x).ne'
  rw [Lf]
  field_simp

/-- Eq. (5.3): `L(S) = k/n - ∑_{j ∈ S} p_j(S) r_j(S)`. -/
lemma Lf_eq (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) {S : Finset (Fin n)} (hS : S.Nonempty)
    (x : Fin n → α) :
    Lf P S x = (S.card : ℝ) / n - ∑ j ∈ S, posterior P S x j * rr P S j x := by
  have hf := (f_pos hpos hn S x).ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrec := f_rec P hn hS x
  have h2 : ∑ j ∈ S, (1 - posterior P S x j) * f P (S.erase j) x
      = ∑ j ∈ S, f P (S.erase j) x - ∑ j ∈ S, posterior P S x j * f P (S.erase j) x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ j ∈ S, posterior P S x j * rr P S j x
      = (∑ j ∈ S, posterior P S x j * f P (S.erase j) x) / f P S x := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [rr]; ring
  rw [h2, rho] at hrec
  have hA : ∑ j ∈ S, f P (S.erase j) x
      = (S.card : ℝ) * (1 - 1 / (n : ℝ)) * f P S x
        + ∑ j ∈ S, posterior P S x j * f P (S.erase j) x := by linarith
  rw [Lf, Yf_eq_card_mul_sub, h3, hA]
  field_simp
  ring

lemma Lf_le (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) {S : Finset (Fin n)} (hS : S.Nonempty)
    (x : Fin n → α) : Lf P S x ≤ (S.card : ℝ) / n := by
  rw [Lf_eq hpos hn hS x]
  have : 0 ≤ ∑ j ∈ S, posterior P S x j * rr P S j x :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (posterior_pos hpos hn S x j).le (rr_pos hpos hn S j x).le
  linarith

/-- For a single object, the deletion ratio is `ρ / (1 - q)`. -/
lemma rr_singleton (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (j : Fin n) (x : Fin n → α) :
    rr P {j} j x = rho n / (1 - posterior P {j} x j) := by
  have hrec := f_rec P hn (singleton_nonempty j) x
  simp only [card_singleton, sum_singleton, erase_singleton, f_empty, Nat.cast_one, one_mul,
    mul_one] at hrec
  have hρ := (rho_pos hn).ne'
  have hf := (f_pos hpos hn {j} x).ne'
  rw [rr, erase_singleton, f_empty, ← hrec]
  field_simp

end Pos

end HiddenTarget
