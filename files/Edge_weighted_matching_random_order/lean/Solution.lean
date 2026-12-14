import RandomOrderCert

/-!
# The statements, with proofs

The same theorems as in `Challenge.lean`, under the same names, each proved by the
corresponding theorem of the library `RandomOrderCert`.  At the end of the file the axioms of
every theorem are printed and compared with the expected list, so that `lake build` fails if
a proof ever depends on anything but the three standard axioms of Lean.
-/

open Finset

/-- **Lemma 1.5 (hidden target).**  Object `j ∈ Fin n` carries the data `X j : α`, and
`T : Fin n` is the target; `P x j = Pr[X = x, T = j]` is an arbitrary joint law.  The objects
are revealed in uniformly random order.  The probability that no flag is raised is at most
`(1 - 1/n)^n`. -/
theorem hidden_target {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : (Fin n → α) → Fin n → ℝ) (hP : ∀ x j, 0 ≤ P x j) (hP1 : ∑ x, ∑ j, P x j = 1) :
    HiddenTarget.noFlagProb P ≤ (1 - 1 / (n : ℝ)) ^ n :=
  HiddenTarget.hidden_target P hP hP1

/-- **Lemma 1.5**, with `p_k` written out as in the paper: the posterior probability that the
object just revealed is the target, given the names and the data of the objects revealed so
far, *in their order*. -/
theorem hidden_target_ordered {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : (Fin n → α) → Fin n → ℝ) (hP : ∀ x j, 0 ≤ P x j) (hP1 : ∑ x, ∑ j, P x j = 1) :
    (∑ σ : Equiv.Perm (Fin n), ∑ x : Fin n → α,
        (∑ j, P x j) * ∏ k : Fin n, (1 - HiddenTarget.orderedPosterior P σ k x (σ k)))
      / (n.factorial : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ n := by
  rw [← HiddenTarget.noFlagProb_eq_ordered]
  exact HiddenTarget.hidden_target P hP hP1

/-- **Proposition D.2(c)**: the ratio of the profile `μ*` is below `0.5998`. -/
theorem profile_ratio : Profile.R < 0.5998 :=
  Profile.R_lt

/-- **Proposition D.2(c)**, the six-digit values: `M = 0.518114`, `x(1) = 0.593135`,
`∫ π_b dμ* = 0.317335`, `L = 0.000040`, and `R(μ*) = 0.599764…`. -/
theorem profile_values :
    |Profile.M - 0.518114| ≤ 5e-7 ∧ |Profile.x1 - 0.593135| ≤ 5e-7 ∧
      |Profile.B - 0.317335| ≤ 5e-7 ∧ |Profile.L - 0.000040| ≤ 5e-7 ∧
      0.599764 < Profile.R ∧ Profile.R < 0.599765 :=
  ⟨Profile.values.1, Profile.values.2.1, Profile.values.2.2.1, Profile.values.2.2.2,
    Profile.R_bounds.1, Profile.R_bounds.2⟩

/-- **Proposition D.2(a)**: the supply `w` is nonincreasing and at least `0.21`; on both
classes the density is nonnegative, `π_w ≥ 0.05`, and the type satisfies
`0 ≤ u ≤ p ≤ v ≤ s ≤ T` (class I has `p = u`, class II has `u = 0`). -/
theorem profile_feasible :
    Antitone Profile.w ∧ (∀ t, 0.21 ≤ Profile.w t) ∧
      (∀ u : ℝ, 0 ≤ u → u ≤ 0.36 →
        0 ≤ Profile.rhoI u ∧ 0.05 ≤ Profile.piW u u (Profile.vI u) (Profile.sI u) ∧
          u ≤ Profile.vI u ∧ Profile.vI u ≤ Profile.sI u ∧ Profile.sI u ≤ Profile.T) ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ Profile.T →
        0 ≤ Profile.rhoII s ∧ 0.05 ≤ Profile.piW 0 (Profile.pII s) (Profile.vII s) s ∧
          0 ≤ Profile.pII s ∧ Profile.pII s ≤ Profile.vII s ∧ Profile.vII s ≤ s) := by
  refine ⟨Profile.w_antitone, Profile.w_ge, ?_, ?_⟩
  · intro u h0 h1
    obtain ⟨_, _, h3, h4, h5⟩ := Profile.typeI_order h0 h1
    exact ⟨Profile.rhoI_nonneg h0 h1, Profile.piW_I_ge h0 h1, h3, h4, h5⟩
  · intro s h0 h1
    obtain ⟨_, h2, h3, h4, _⟩ := Profile.typeII_order h0 h1
    exact ⟨Profile.rhoII_nonneg h0 h1, Profile.piW_II_ge h0 h1, h2, h3, h4⟩

/-- **(D.4)**: the return `G(θ)` of a pair, with its two integrals written out. -/
theorem return_formula (u p v s : ℝ) :
    Profile.G u p v s
      = u * Profile.g u + (∫ t in u..p, Profile.g t)
        + (Profile.piA u p v s - Profile.piW u p v s) * Profile.g s
        - (∫ t in v..s, (1 - t + v) * Profile.g t) + Profile.piB u p v s :=
  Profile.G_eq u p v s

/-! ## Axiom audit -/

/-- info: 'hidden_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hidden_target

/-- info: 'hidden_target_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hidden_target_ordered

/-- info: 'profile_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms profile_ratio

/-- info: 'profile_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms profile_values

/-- info: 'profile_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms profile_feasible

/-- info: 'return_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms return_formula
