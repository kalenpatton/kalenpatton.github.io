import RandomOrderCert.HiddenTarget.Prob.Nondeg

/-!
# Removing the positivity assumption (the perturbation at the start of Section 5.1)

For an arbitrary law `P` and a positive law `U`, the law `(1 - ε) P + ε U` is positive, so
`hidden_target_pos` applies to it.  As `ε → 0⁺`, the contribution of every order `σ` and of
every data vector `x` with `Pr[X = x] > 0` converges to its value for `P` (a posterior given
`X_S = x_S` is a quotient of affine functions of `ε` whose denominator tends to
`Pr[X_S = x_S] ≥ Pr[X = x] > 0`).  The data vectors with `Pr[X = x] = 0` contribute nothing
to `noFlagProb P` and a nonnegative amount to the perturbed quantity.
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology

namespace HiddenTarget

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The contribution of the order `σ` and of the data `x` to `noFlagProb P`. -/
noncomputable def nfTerm (P : (Fin n → α) → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → α) : ℝ :=
  (∑ j, P x j) * ∏ k : Fin n, (1 - posterior P (revealed σ k) x (σ k))

lemma noFlagProb_eq_sum (P : (Fin n → α) → Fin n → ℝ) :
    noFlagProb P = (∑ σ : Equiv.Perm (Fin n), ∑ x, nfTerm P σ x) / (n.factorial : ℝ) := rfl

/-- The mixture `(1 - ε) P + ε U`. -/
def pert (P U : (Fin n → α) → Fin n → ℝ) (ε : ℝ) : (Fin n → α) → Fin n → ℝ :=
  fun x j => (1 - ε) * P x j + ε * U x j

section Nonneg

variable {P U : (Fin n → α) → Fin n → ℝ}

lemma joint_nonneg (hP : ∀ x j, 0 ≤ P x j) (S : Finset (Fin n)) (x : Fin n → α) (j : Fin n) :
    0 ≤ joint P S x j :=
  Finset.sum_nonneg fun y _ => hP y j

lemma posterior_le_one (hP : ∀ x j, 0 ≤ P x j) (S : Finset (Fin n)) (x : Fin n → α)
    (j : Fin n) : posterior P S x j ≤ 1 :=
  div_le_one_of_le₀
    (Finset.single_le_sum (f := fun i => joint P S x i) (fun i _ => joint_nonneg hP S x i)
      (mem_univ j))
    (Finset.sum_nonneg fun i _ => joint_nonneg hP S x i)

lemma nfTerm_nonneg (hP : ∀ x j, 0 ≤ P x j) (σ : Equiv.Perm (Fin n)) (x : Fin n → α) :
    0 ≤ nfTerm P σ x :=
  mul_nonneg (Finset.sum_nonneg fun j _ => hP x j)
    (Finset.prod_nonneg fun _ _ => sub_nonneg.mpr (posterior_le_one hP _ x _))

lemma wt_le_sum_joint (hP : ∀ x j, 0 ≤ P x j) (S : Finset (Fin n)) (x : Fin n → α) :
    wt P x ≤ ∑ i, joint P S x i := by
  rw [sum_joint]
  exact Finset.single_le_sum (f := fun y => wt P y) (fun y _ => wt_nonneg hP y)
    (self_mem_cylinder S x)

lemma pert_pos (hP : ∀ x j, 0 ≤ P x j) (hU : ∀ x j, 0 < U x j) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1) : ∀ x j, 0 < pert P U ε x j := by
  intro x j
  have a := mul_nonneg (sub_nonneg.mpr h1.le) (hP x j)
  have b := mul_pos h0 (hU x j)
  simp only [pert]
  linarith

lemma pert_sum (hP1 : ∑ x, ∑ j, P x j = 1) (hU1 : ∑ x, ∑ j, U x j = 1) (ε : ℝ) :
    ∑ x, ∑ j, pert P U ε x j = 1 := by
  simp only [pert, Finset.sum_add_distrib, ← Finset.mul_sum, hP1, hU1]
  ring

end Nonneg

/-! ## The limit `ε → 0⁺` -/

section Limit

variable (P U : (Fin n → α) → Fin n → ℝ)

lemma pert_tendsto (x : Fin n → α) (j : Fin n) :
    Tendsto (fun ε : ℝ => pert P U ε x j) (𝓝[>] 0) (𝓝 (P x j)) := by
  have hc : Continuous fun ε : ℝ => (1 - ε) * P x j + ε * U x j := by fun_prop
  have h := hc.tendsto 0
  simp only [sub_zero, one_mul, zero_mul, add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma joint_pert_tendsto (S : Finset (Fin n)) (x : Fin n → α) (j : Fin n) :
    Tendsto (fun ε : ℝ => joint (pert P U ε) S x j) (𝓝[>] 0) (𝓝 (joint P S x j)) := by
  simp only [joint]
  exact tendsto_finsetSum _ fun y _ => pert_tendsto P U y j

variable {P}

lemma posterior_pert_tendsto (hP : ∀ x j, 0 ≤ P x j) (S : Finset (Fin n)) {x : Fin n → α}
    (hx : 0 < wt P x) (j : Fin n) :
    Tendsto (fun ε : ℝ => posterior (pert P U ε) S x j) (𝓝[>] 0) (𝓝 (posterior P S x j)) := by
  simp only [posterior]
  exact (joint_pert_tendsto P U S x j).div
    (tendsto_finsetSum _ fun i _ => joint_pert_tendsto P U S x i)
    (lt_of_lt_of_le hx (wt_le_sum_joint hP S x)).ne'

lemma nfTerm_pert_tendsto (hP : ∀ x j, 0 ≤ P x j) (σ : Equiv.Perm (Fin n)) {x : Fin n → α}
    (hx : 0 < wt P x) :
    Tendsto (fun ε : ℝ => nfTerm (pert P U ε) σ x) (𝓝[>] 0) (𝓝 (nfTerm P σ x)) := by
  simp only [nfTerm]
  exact (tendsto_finsetSum _ fun j _ => pert_tendsto P U x j).mul
    (tendsto_finsetProd _ fun k _ =>
      tendsto_const_nhds.sub (posterior_pert_tendsto U hP _ hx _))

end Limit

variable {P : (Fin n → α) → Fin n → ℝ}

/-- A positive law on `(Fin n → α) × Fin n` (the uniform one), if there is any law at all. -/
lemma exists_pos_law (hP1 : ∑ x, ∑ j, P x j = 1) (hn : 2 ≤ n) :
    ∃ U : (Fin n → α) → Fin n → ℝ, (∀ x j, 0 < U x j) ∧ ∑ x, ∑ j, U x j = 1 := by
  have hne : Nonempty (Fin n → α) := by
    by_contra h
    have : IsEmpty (Fin n → α) := not_nonempty_iff.mp h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hP1
    exact zero_ne_one hP1
  have hc1 : (0 : ℝ) < (Fintype.card (Fin n → α) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc2 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun _ _ => 1 / ((Fintype.card (Fin n → α) : ℝ) * n),
    fun _ _ => one_div_pos.mpr (mul_pos hc1 hc2), ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The hidden-target lemma for `n ≥ 2`. -/
theorem hidden_target_of_two_le (hP : ∀ x j, 0 ≤ P x j) (hP1 : ∑ x, ∑ j, P x j = 1)
    (hn : 2 ≤ n) : noFlagProb P ≤ (1 - 1 / (n : ℝ)) ^ n := by
  obtain ⟨U, hU, hU1⟩ := exists_pos_law hP1 hn
  obtain ⟨supp, hsupp⟩ : ∃ s : Finset (Fin n → α), s = univ.filter fun x => 0 < wt P x :=
    ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ supp ↔ 0 < wt P x := fun x => by rw [hsupp]; simp
  have hlim : Tendsto
      (fun ε : ℝ => (∑ σ : Equiv.Perm (Fin n), ∑ x ∈ supp, nfTerm (pert P U ε) σ x)
        / (n.factorial : ℝ))
      (𝓝[>] 0)
      (𝓝 ((∑ σ : Equiv.Perm (Fin n), ∑ x ∈ supp, nfTerm P σ x) / (n.factorial : ℝ))) :=
    (tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun x hx =>
      nfTerm_pert_tendsto U hP σ ((hmem x).mp hx)).div_const _
  have h0 : (∑ σ : Equiv.Perm (Fin n), ∑ x ∈ supp, nfTerm P σ x) / (n.factorial : ℝ)
      = noFlagProb P := by
    rw [noFlagProb_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_subset (subset_univ _) fun x _ hx => ?_
    have hw : ∑ j, P x j = 0 :=
      le_antisymm (not_lt.mp fun h => hx ((hmem x).mpr h)) (wt_nonneg hP x)
    rw [nfTerm, hw, zero_mul]
  rw [← h0]
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hposε := pert_pos hP hU hε.1 hε.2
  refine le_trans ?_ (hidden_target_pos hposε (pert_sum hP1 hU1 ε) hn)
  rw [noFlagProb_eq_sum]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun x _ _ => nfTerm_nonneg (fun x j => (hposε x j).le) σ x) (Nat.cast_nonneg _)

end HiddenTarget
