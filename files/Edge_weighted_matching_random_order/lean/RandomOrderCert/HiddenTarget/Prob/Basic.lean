import RandomOrderCert.HiddenTarget.Defs

/-!
# Finite probability: cylinders, measurability, and the tower property

Expectations are finite sums:

* `Ew P g = ∑ x, Pr[X = x] g x = E[g(X)]`,
* `Ej P j g = ∑ x, Pr[X = x, T = j] g x = E[g(X) 1{T = j}]`.

A function `g` of the data is `Meas S` if it depends only on the data of the objects in `S`.
The tower property `E[Pr[T = j | X_S] g] = E[g 1{T = j}]` for such `g` is `tower`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace HiddenTarget

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Cylinders -/

lemma mem_cylinder {S : Finset (Fin n)} {x y : Fin n → α} :
    y ∈ cylinder S x ↔ ∀ i ∈ S, y i = x i := by
  simp [cylinder]

lemma self_mem_cylinder (S : Finset (Fin n)) (x : Fin n → α) : x ∈ cylinder S x :=
  mem_cylinder.mpr fun _ _ => rfl

lemma mem_cylinder_comm {S : Finset (Fin n)} {x y : Fin n → α} :
    y ∈ cylinder S x ↔ x ∈ cylinder S y := by
  simp only [mem_cylinder]
  exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩

lemma cylinder_congr {S : Finset (Fin n)} {x y : Fin n → α} (h : ∀ i ∈ S, x i = y i) :
    cylinder S x = cylinder S y := by
  ext z
  simp only [mem_cylinder]
  exact ⟨fun hz i hi => (hz i hi).trans (h i hi), fun hz i hi => (hz i hi).trans (h i hi).symm⟩

/-- Exchanging the order of summation over pairs of data vectors that agree on `S`. -/
lemma sum_cylinder_comm (S : Finset (Fin n)) (F G : (Fin n → α) → ℝ) :
    ∑ x, F x * ∑ y ∈ cylinder S x, G y = ∑ y, G y * ∑ x ∈ cylinder S y, F x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm' (s' := fun y => cylinder S y) (t' := univ)]
  · exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => mul_comm _ _
  · intro x y
    simp only [mem_univ, true_and, and_true]
    exact mem_cylinder_comm

/-! ## Functions of the data of a set of objects -/

/-- `g` depends only on the data of the objects in `S`. -/
def Meas (S : Finset (Fin n)) (g : (Fin n → α) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → g x = g y

namespace Meas

variable {S S' : Finset (Fin n)} {g h : (Fin n → α) → ℝ}

lemma const (c : ℝ) : Meas S (fun _ : Fin n → α => c) := fun _ _ _ => rfl

lemma mono (hSS : S ⊆ S') (hg : Meas S g) : Meas S' g :=
  fun x y hxy => hg x y fun i hi => hxy i (hSS hi)

lemma comp (φ : ℝ → ℝ) (hg : Meas S g) : Meas S (fun x => φ (g x)) :=
  fun x y hxy => by simp only [hg x y hxy]

lemma comp₂ (φ : ℝ → ℝ → ℝ) (hg : Meas S g) (hh : Meas S h) :
    Meas S (fun x => φ (g x) (h x)) :=
  fun x y hxy => by simp only [hg x y hxy, hh x y hxy]

lemma add (hg : Meas S g) (hh : Meas S h) : Meas S (fun x => g x + h x) :=
  comp₂ (· + ·) hg hh

lemma sub (hg : Meas S g) (hh : Meas S h) : Meas S (fun x => g x - h x) :=
  comp₂ (· - ·) hg hh

lemma mul (hg : Meas S g) (hh : Meas S h) : Meas S (fun x => g x * h x) :=
  comp₂ (· * ·) hg hh

lemma div (hg : Meas S g) (hh : Meas S h) : Meas S (fun x => g x / h x) :=
  comp₂ (· / ·) hg hh

lemma sum {ι : Type*} (s : Finset ι) {G : ι → (Fin n → α) → ℝ} (hG : ∀ i ∈ s, Meas S (G i)) :
    Meas S (fun x => ∑ i ∈ s, G i x) :=
  fun x y hxy => Finset.sum_congr rfl fun i hi => hG i hi x y hxy

end Meas

lemma joint_meas (P : (Fin n → α) → Fin n → ℝ) (S : Finset (Fin n)) (j : Fin n) :
    Meas S (fun x => joint P S x j) :=
  fun x y hxy => by simp only [joint, cylinder_congr hxy]

lemma posterior_meas (P : (Fin n → α) → Fin n → ℝ) (S : Finset (Fin n)) (j : Fin n) :
    Meas S (fun x => posterior P S x j) :=
  fun x y hxy => by simp only [posterior, joint, cylinder_congr hxy]

/-! ## Expectations -/

section Expect

variable (P : (Fin n → α) → Fin n → ℝ)

/-- `wt P x = Pr[X = x]`. -/
def wt (x : Fin n → α) : ℝ := ∑ j, P x j

/-- `Ew P g = E[g(X)]`. -/
def Ew (g : (Fin n → α) → ℝ) : ℝ := ∑ x, wt P x * g x

/-- `Ej P j g = E[g(X) 1{T = j}]`. -/
def Ej (j : Fin n) (g : (Fin n → α) → ℝ) : ℝ := ∑ x, P x j * g x

/-- `qS P S x = Pr[T ∈ S | X_S = x_S]`. -/
noncomputable def qS (S : Finset (Fin n)) (x : Fin n → α) : ℝ := ∑ j ∈ S, posterior P S x j

lemma Ew_congr {g h : (Fin n → α) → ℝ} (hgh : ∀ x, g x = h x) : Ew P g = Ew P h := by
  simp only [Ew, hgh]

lemma Ew_add (g h : (Fin n → α) → ℝ) : Ew P (fun x => g x + h x) = Ew P g + Ew P h := by
  simp only [Ew, mul_add, Finset.sum_add_distrib]

lemma Ew_sub (g h : (Fin n → α) → ℝ) : Ew P (fun x => g x - h x) = Ew P g - Ew P h := by
  simp only [Ew, mul_sub, Finset.sum_sub_distrib]

lemma Ew_const_mul (c : ℝ) (g : (Fin n → α) → ℝ) : Ew P (fun x => c * g x) = c * Ew P g := by
  simp only [Ew, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma Ew_sum {ι : Type*} (s : Finset ι) (G : ι → (Fin n → α) → ℝ) :
    Ew P (fun x => ∑ i ∈ s, G i x) = ∑ i ∈ s, Ew P (G i) := by
  simp only [Ew, Finset.mul_sum]
  exact Finset.sum_comm

lemma Ej_congr (j : Fin n) {g h : (Fin n → α) → ℝ} (hgh : ∀ x, g x = h x) :
    Ej P j g = Ej P j h := by
  simp only [Ej, hgh]

lemma Ej_add (j : Fin n) (g h : (Fin n → α) → ℝ) :
    Ej P j (fun x => g x + h x) = Ej P j g + Ej P j h := by
  simp only [Ej, mul_add, Finset.sum_add_distrib]

lemma Ej_sub (j : Fin n) (g h : (Fin n → α) → ℝ) :
    Ej P j (fun x => g x - h x) = Ej P j g - Ej P j h := by
  simp only [Ej, mul_sub, Finset.sum_sub_distrib]

lemma Ej_const_mul (j : Fin n) (c : ℝ) (g : (Fin n → α) → ℝ) :
    Ej P j (fun x => c * g x) = c * Ej P j g := by
  simp only [Ej, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma Ej_sum (j : Fin n) {ι : Type*} (s : Finset ι) (G : ι → (Fin n → α) → ℝ) :
    Ej P j (fun x => ∑ i ∈ s, G i x) = ∑ i ∈ s, Ej P j (G i) := by
  simp only [Ej, Finset.mul_sum]
  exact Finset.sum_comm

lemma sum_Ej (g : (Fin n → α) → ℝ) : ∑ j, Ej P j g = Ew P g := by
  simp only [Ej, Ew, wt, Finset.sum_mul]
  exact Finset.sum_comm

lemma sum_joint (S : Finset (Fin n)) (x : Fin n → α) :
    ∑ i, joint P S x i = ∑ y ∈ cylinder S x, wt P y := by
  simp only [joint, wt]
  exact Finset.sum_comm

lemma qS_meas (S : Finset (Fin n)) : Meas S (qS P S) :=
  Meas.sum S fun j _ => posterior_meas P S j

@[simp] lemma qS_empty (x : Fin n → α) : qS P ∅ x = 0 := by simp [qS]

end Expect

/-! ## Monotonicity (nonnegative `P`) -/

section Nonneg

variable {P : (Fin n → α) → Fin n → ℝ}

lemma wt_nonneg (hP : ∀ x j, 0 ≤ P x j) (x : Fin n → α) : 0 ≤ wt P x :=
  Finset.sum_nonneg fun j _ => hP x j

lemma Ew_mono (hP : ∀ x j, 0 ≤ P x j) {g h : (Fin n → α) → ℝ} (hgh : ∀ x, g x ≤ h x) :
    Ew P g ≤ Ew P h :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hgh x) (wt_nonneg hP x)

lemma Ej_mono (hP : ∀ x j, 0 ≤ P x j) (j : Fin n) {g h : (Fin n → α) → ℝ}
    (hgh : ∀ x, g x ≤ h x) : Ej P j g ≤ Ej P j h :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hgh x) (hP x j)

end Nonneg

/-! ## Positive laws: posteriors in `(0, 1)` and the tower property -/

section Pos

variable {P : (Fin n → α) → Fin n → ℝ}

lemma joint_pos (hpos : ∀ x j, 0 < P x j) (S : Finset (Fin n)) (x : Fin n → α) (j : Fin n) :
    0 < joint P S x j :=
  Finset.sum_pos (fun y _ => hpos y j) ⟨x, self_mem_cylinder S x⟩

lemma sum_joint_pos (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (S : Finset (Fin n))
    (x : Fin n → α) : 0 < ∑ i, joint P S x i := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact Finset.sum_pos (fun i _ => joint_pos hpos S x i) univ_nonempty

lemma posterior_pos (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (S : Finset (Fin n))
    (x : Fin n → α) (j : Fin n) : 0 < posterior P S x j :=
  div_pos (joint_pos hpos S x j) (sum_joint_pos hpos hn S x)

lemma posterior_lt_one (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (S : Finset (Fin n))
    (x : Fin n → α) (j : Fin n) : posterior P S x j < 1 := by
  rw [posterior, div_lt_one (sum_joint_pos hpos hn S x)]
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨i, hi⟩ := exists_ne j
  calc joint P S x j < joint P S x j + joint P S x i := by linarith [joint_pos hpos S x i]
    _ = ∑ k ∈ {j, i}, joint P S x k := by rw [Finset.sum_pair hi.symm]
    _ ≤ ∑ k, joint P S x k :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun k _ _ => (joint_pos hpos S x k).le

lemma sum_posterior (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (S : Finset (Fin n))
    (x : Fin n → α) : ∑ j, posterior P S x j = 1 := by
  simp only [posterior]
  rw [← Finset.sum_div, div_self (sum_joint_pos hpos hn S x).ne']

lemma qS_univ (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (x : Fin n → α) : qS P univ x = 1 :=
  sum_posterior hpos hn univ x

lemma qS_pos (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) {S : Finset (Fin n)} (hS : S.Nonempty)
    (x : Fin n → α) : 0 < qS P S x :=
  Finset.sum_pos (fun j _ => posterior_pos hpos hn S x j) hS

lemma qS_le_one (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (S : Finset (Fin n))
    (x : Fin n → α) : qS P S x ≤ 1 := by
  rw [← sum_posterior hpos hn S x]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S)
    fun j _ _ => (posterior_pos hpos hn S x j).le

/-- The tower property: `E[Pr[T = j | X_S] g] = E[g 1{T = j}]` if `g` is a function of the data
of `S`. -/
theorem tower (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) {S : Finset (Fin n)}
    {g : (Fin n → α) → ℝ} (hg : Meas S g) (j : Fin n) :
    Ew P (fun x => posterior P S x j * g x) = Ej P j g := by
  obtain ⟨W, hW⟩ : ∃ W : (Fin n → α) → ℝ, ∀ x, W x = ∑ i, joint P S x i := ⟨_, fun _ => rfl⟩
  have hWpos : ∀ x, 0 < W x := fun x => by rw [hW]; exact sum_joint_pos hpos hn S x
  have hWmeas : Meas S W := fun x y hxy => by simp only [hW, joint, cylinder_congr hxy]
  have hWsum : ∀ y, W y = ∑ x ∈ cylinder S y, wt P x := fun y => by rw [hW, sum_joint]
  calc Ew P (fun x => posterior P S x j * g x)
      = ∑ x, (wt P x * (g x / W x)) * ∑ y ∈ cylinder S x, P y j := by
        simp only [Ew]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [posterior, ← hW x, joint]
        ring
    _ = ∑ y, P y j * ∑ x ∈ cylinder S y, wt P x * (g x / W x) := sum_cylinder_comm S _ _
    _ = ∑ y, P y j * ((g y / W y) * ∑ x ∈ cylinder S y, wt P x) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hg x y (mem_cylinder.mp hx), hWmeas x y (mem_cylinder.mp hx)]
        ring
    _ = Ej P j g := by
        simp only [Ej]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← hWsum y]
        have := (hWpos y).ne'
        field_simp

/-- `E[g 1{T ∉ S}] = E[(1 - Pr[T ∈ S | X_S]) g]` if `g` is a function of the data of `S`. -/
lemma sum_Ej_compl (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) {S : Finset (Fin n)}
    {g : (Fin n → α) → ℝ} (hg : Meas S g) :
    ∑ j ∈ univ \ S, Ej P j g = Ew P (fun x => (1 - qS P S x) * g x) := by
  have h1 : ∑ j ∈ univ \ S, Ej P j g = Ew P g - ∑ j ∈ S, Ej P j g := by
    have := Finset.sum_sdiff (subset_univ S) (f := fun j => Ej P j g)
    rw [sum_Ej] at this
    linarith
  have h2 : ∑ j ∈ S, Ej P j g = Ew P (fun x => qS P S x * g x) := by
    simp only [qS, Finset.sum_mul]
    rw [Ew_sum]
    exact Finset.sum_congr rfl fun j _ => (tower hpos hn hg j).symm
  rw [h1, h2, ← Ew_sub]
  exact Ew_congr P fun x => by ring

/-- `∑_{j ∈ S} E[g 1{T = j}] = E[Pr[T ∈ S | X_S] g]`. -/
lemma sum_Ej_mem (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) {S S' : Finset (Fin n)}
    {g : (Fin n → α) → ℝ} (hg : Meas S g) :
    ∑ j ∈ S', Ej P j g = Ew P (fun x => (∑ j ∈ S', posterior P S x j) * g x) := by
  simp only [Finset.sum_mul]
  rw [Ew_sum]
  exact Finset.sum_congr rfl fun j _ => (tower hpos hn hg j).symm

end Pos

end HiddenTarget
