import RandomOrderCert.HiddenTarget.Defs

/-!
# Sums over orders

For a cost `c S j` of revealing object `j` last among the objects of `S`, the sum over all
permutations `σ` of `∏_k c {σ 0, …, σ k} (σ k)` satisfies a recursion on the last object:
`perm_sum_eq_ordSum`.  This is "conditioning on the last object of the order" in Section 5.1.
-/

open Finset

namespace HiddenTarget

variable {n : ℕ}

/-- The sum, over all orders `(j_1, …, j_k)` of a `k`-set `S`, of
`∏_i c {j_1, …, j_i} j_i`, defined by recursion on the last object. -/
def ordSum (c : Finset (Fin n) → Fin n → ℝ) : ℕ → Finset (Fin n) → ℝ
  | 0, _ => 1
  | k + 1, S => ∑ j ∈ S, c S j * ordSum c k (S.erase j)

/-- The product `∏_i c {e 0, …, e i} (e i)` along a sequence `e`. -/
def stepProd (c : Finset (Fin n) → Fin n → ℝ) {k : ℕ} (e : Fin k → Fin n) : ℝ :=
  ∏ i : Fin k, c ((Iic i).image e) (e i)

/-- `stepProd c e` if `e` is an order of `S`, and `0` otherwise. -/
def ordTerm (c : Finset (Fin n) → Fin n → ℝ) (S : Finset (Fin n)) {k : ℕ} (e : Fin k → Fin n) :
    ℝ :=
  if Function.Injective e ∧ univ.image e = S then stepProd c e else 0

lemma image_snoc_Iic_castSucc {k : ℕ} (e : Fin k → Fin n) (j : Fin n) (i : Fin k) :
    (Iic i.castSucc).image (Fin.snoc e j : Fin (k + 1) → Fin n) = (Iic i).image e := by
  ext a
  simp only [mem_image, mem_Iic]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hlt : (m : ℕ) < k := lt_of_le_of_lt (Fin.le_def.mp hm) (by simp)
    have hm' : m = Fin.castSucc ⟨m, hlt⟩ := by ext; simp
    refine ⟨⟨m, hlt⟩, ?_, ?_⟩
    · rw [hm'] at hm
      exact Fin.castSucc_le_castSucc_iff.mp hm
    · conv_rhs => rw [hm']
      rw [Fin.snoc_castSucc]
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m.castSucc, Fin.castSucc_le_castSucc_iff.mpr hm, by simp⟩

lemma image_snoc_univ {k : ℕ} (e : Fin k → Fin n) (j : Fin n) :
    (univ : Finset (Fin (k + 1))).image (Fin.snoc e j : Fin (k + 1) → Fin n)
      = insert j (univ.image e) := by
  ext a
  simp only [mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨m, rfl⟩
    induction m using Fin.lastCases with
    | last => left; simp
    | cast i => right; exact ⟨i, by simp⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨Fin.last k, by simp⟩
    · exact ⟨i.castSucc, by simp⟩

lemma snoc_cond {k : ℕ} (S : Finset (Fin n)) (e : Fin k → Fin n) (j : Fin n) :
    (Function.Injective (Fin.snoc e j : Fin (k + 1) → Fin n)
        ∧ univ.image (Fin.snoc e j : Fin (k + 1) → Fin n) = S)
      ↔ j ∈ S ∧ (Function.Injective e ∧ univ.image e = S.erase j) := by
  rw [Fin.snoc_injective_iff, image_snoc_univ]
  have hrange : j ∈ Set.range e ↔ j ∈ univ.image e := by simp
  constructor
  · rintro ⟨⟨hinj, hj⟩, hS⟩
    rw [hrange] at hj
    refine ⟨by rw [← hS]; exact mem_insert_self _ _, hinj, ?_⟩
    rw [← hS, Finset.erase_insert hj]
  · rintro ⟨hjS, hinj, him⟩
    refine ⟨⟨hinj, ?_⟩, ?_⟩
    · rw [hrange, him]
      exact Finset.notMem_erase j S
    · rw [him, Finset.insert_erase hjS]

lemma stepProd_snoc {k : ℕ} (c : Finset (Fin n) → Fin n → ℝ) (e : Fin k → Fin n) (j : Fin n) :
    stepProd c (Fin.snoc e j : Fin (k + 1) → Fin n)
      = stepProd c e * c (insert j (univ.image e)) j := by
  unfold stepProd
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [image_snoc_Iic_castSucc, Fin.snoc_castSucc]
  · have hI : Iic (Fin.last k) = (univ : Finset (Fin (k + 1))) := by
      ext m; simp [Fin.le_last]
    rw [Fin.snoc_last, hI, image_snoc_univ]

lemma ordTerm_snoc {k : ℕ} (c : Finset (Fin n) → Fin n → ℝ) (S : Finset (Fin n))
    (e : Fin k → Fin n) (j : Fin n) :
    ordTerm c S (Fin.snoc e j : Fin (k + 1) → Fin n)
      = if j ∈ S then c S j * ordTerm c (S.erase j) e else 0 := by
  unfold ordTerm
  rw [stepProd_snoc]
  by_cases hQ : Function.Injective (Fin.snoc e j : Fin (k + 1) → Fin n)
      ∧ univ.image (Fin.snoc e j : Fin (k + 1) → Fin n) = S
  · have hQ' := (snoc_cond S e j).mp hQ
    have hS : insert j (univ.image e) = S := by rw [← image_snoc_univ]; exact hQ.2
    rw [ite_eq_left hQ, ite_eq_left hQ'.1, ite_eq_left hQ'.2, hS]
    ring
  · rw [ite_eq_right hQ]
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj, ite_eq_right (fun h => hQ ((snoc_cond S e j).mpr ⟨hj, h⟩))]
      ring
    · rw [ite_eq_right hj]

/-- The sum of `stepProd c` over all orders of a `k`-set `S` is `ordSum c k S`. -/
theorem sum_ordTerm (c : Finset (Fin n) → Fin n → ℝ) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      ∑ e : Fin k → Fin n, ordTerm c S e = ordSum c k S := by
  intro k
  induction k with
  | zero =>
    intro S hS
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
    simp [ordTerm, stepProd, ordSum, Function.injective_of_subsingleton]
  | succ k ih =>
    intro S hS
    have hsum := Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k + 1) => Fin n))
      (fun p : Fin n × (Fin k → Fin n) => ordTerm c S (Fin.snoc p.2 p.1 : Fin (k + 1) → Fin n))
      (fun e : Fin (k + 1) → Fin n => ordTerm c S e) (fun p => rfl)
    rw [← hsum, Fintype.sum_prod_type]
    simp only [ordTerm_snoc]
    calc ∑ j : Fin n, ∑ e : Fin k → Fin n,
            (if j ∈ S then c S j * ordTerm c (S.erase j) e else 0)
        = ∑ j : Fin n, if j ∈ S then c S j * ordSum c k (S.erase j) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ S
          · simp only [ite_eq_left hj]
            rw [← Finset.mul_sum, ih (S.erase j) (by rw [Finset.card_erase_of_mem hj, hS]; rfl)]
          · simp only [ite_eq_right hj, Finset.sum_const_zero]
      _ = ∑ j ∈ S, c S j * ordSum c k (S.erase j) := by
          rw [← Finset.sum_filter]
          congr 1
          ext j
          simp
      _ = ordSum c (k + 1) S := rfl

/-- The sum over all permutations of the product over the steps is the recursive sum over
orders of the full set. -/
theorem perm_sum_eq_ordSum (c : Finset (Fin n) → Fin n → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), ∏ k : Fin n, c (revealed σ k) (σ k) = ordSum c n univ := by
  rw [← sum_ordTerm c n univ (by simp)]
  have h1 : ∑ e : Fin n → Fin n, ordTerm c univ e
      = ∑ e ∈ univ.filter (fun e : Fin n → Fin n => Function.Injective e ∧ univ.image e = univ),
          stepProd c e := by
    rw [Finset.sum_filter]
    rfl
  rw [h1]
  refine Finset.sum_bij (fun σ _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨σ.injective, Finset.image_univ_of_surjective σ.surjective⟩
  · intro σ _ τ _ h
    exact DFunLike.coe_injective h
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    exact ⟨Equiv.ofBijective e ⟨he.1, Finite.injective_iff_surjective.mp he.1⟩, mem_univ _, rfl⟩
  · intro σ _
    rfl

end HiddenTarget
