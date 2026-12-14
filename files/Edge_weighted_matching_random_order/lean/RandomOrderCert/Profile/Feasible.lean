import RandomOrderCert.Profile.Tools

/-!
# Proposition D.2(a): the elementary feasibility facts of the profile `μ*`

* `w_antitone`, `w_ge`: the supply `w` is nonincreasing, and `w ≥ 0.21`;
* `typeI_order`, `typeII_order`: all types satisfy `0 ≤ u ≤ p ≤ v ≤ s ≤ T`;
* `piW_I_ge`, `piW_II_ge`: `π_w ≥ 0.05` for all types, so that the densities are well defined;
* `rhoI_nonneg`, `rhoII_nonneg`: both classes have nonnegative densities;
* `wI_sI`: the supply used by class I at the label `s = s_I(u)` is the density of class I
  times `π_w`, per unit of the label (`ds = du / 4`).
-/

namespace Profile

/-- The supply is nonincreasing. -/
theorem w_antitone : Antitone w := by
  intro a b hab
  unfold w
  split_ifs <;> linarith

/-- The supply is at least `0.21`. -/
theorem w_ge (t : ℝ) : 0.21 ≤ w t := by
  unfold w
  split_ifs <;> linarith

/-- Class I uses at most the available supply. -/
theorem wI_le_w (s : ℝ) : wI s ≤ w s := by
  by_cases h : 0.67 ≤ s ∧ s ≤ 0.76
  · obtain ⟨h1, h2⟩ := h
    rw [wI_in h1 h2]
    unfold w
    split_ifs <;> linarith
  · have hw := w_ge s
    unfold wI
    rw [ite_eq_right h]
    linarith

/-- The types `θ_I(u) = (u, u, v_I(u), s_I(u))` of class I are ordered. -/
theorem typeI_order {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 0.36) :
    0 ≤ u ∧ u ≤ u ∧ u ≤ vI u ∧ vI u ≤ sI u ∧ sI u ≤ T := by
  unfold vI sI T
  refine ⟨h0, le_rfl, ?_, ?_, ?_⟩ <;> linarith

/-- The types `θ_II(s) = (0, p(s), v(s), s)` of class II are ordered. -/
theorem typeII_order {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ T) :
    (0 : ℝ) ≤ 0 ∧ 0 ≤ pII s ∧ pII s ≤ vII s ∧ vII s ≤ s ∧ s ≤ T := by
  unfold T at h1 ⊢
  refine ⟨le_rfl, ?_, ?_, ?_, h1⟩
  · unfold pII
    split_ifs <;> linarith
  · unfold pII vII
    split_ifs <;> linarith
  · unfold vII
    split_ifs <;> linarith

/-- `π_w ≥ 0.05` on class I. -/
theorem piW_I_ge {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 0.36) : 0.05 ≤ piW u u (vI u) (sI u) := by
  unfold piW nu vI sI
  nlinarith

/-- `π_w ≥ 0.05` on class II. -/
theorem piW_II_ge {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ T) : 0.05 ≤ piW 0 (pII s) (vII s) s := by
  unfold T at h1
  unfold piW nu pII vII
  split_ifs <;> nlinarith

/-- The density of class I is nonnegative. -/
theorem rhoI_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 0.36) : 0 ≤ rhoI u := by
  have hπ := piW_I_ge h0 h1
  unfold rhoI
  exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)

/-- The density of class II is nonnegative. -/
theorem rhoII_nonneg {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ T) : 0 ≤ rhoII s := by
  have hπ := piW_II_ge h0 h1
  have hw := wI_le_w s
  unfold rhoII
  exact div_nonneg (by linarith) (by linarith)

/-- The supply used by class I: at the label `s_I(u)`, per unit of the label, it is four times
the density of class I (per unit of `u`) times `π_w`. -/
theorem wI_sI {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 0.36) :
    wI (sI u) = 4 * (rhoI u * piW u u (vI u) (sI u)) := by
  have hπ := piW_I_ge h0 h1
  have hne : piW u u (vI u) (sI u) ≠ 0 := by linarith
  have hs1 : (0.67 : ℝ) ≤ sI u := by unfold sI; linarith
  have hs2 : sI u ≤ 0.76 := by unfold sI; linarith
  rw [wI_in hs1 hs2, rhoI, div_mul_cancel₀ _ hne]
  unfold sI
  ring

end Profile
