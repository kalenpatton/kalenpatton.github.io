import RandomOrderCert.HiddenTarget.Defs
import RandomOrderCert.Profile.Defs

/-!
# The statements

This file contains the statements that are machine-checked, and nothing else: it imports only
Mathlib and the two files of definitions

* `RandomOrderCert/HiddenTarget/Defs.lean` (Lemma 1.5),
* `RandomOrderCert/Profile/Defs.lean` (Appendix D),

and every proof is `sorry`.  The proofs are in `Solution.lean`, which states the same theorems
under the same names; `lake comparator` checks that the statements agree, that the proofs
are accepted by the kernel, and that they use only the three standard axioms.

To trust the certificate it suffices to read this file and the two files of definitions.
-/

open Finset

/-- **Lemma 1.5 (hidden target).**  Object `j ∈ Fin n` carries the data `X j : α`, and
`T : Fin n` is the target; `P x j = Pr[X = x, T = j]` is an arbitrary joint law.  The objects
are revealed in uniformly random order.  The probability that no flag is raised is at most
`(1 - 1/n)^n`. -/
theorem hidden_target {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : (Fin n → α) → Fin n → ℝ) (hP : ∀ x j, 0 ≤ P x j) (hP1 : ∑ x, ∑ j, P x j = 1) :
    HiddenTarget.noFlagProb P ≤ (1 - 1 / (n : ℝ)) ^ n := sorry

/-- **Lemma 1.5**, with `p_k` written out as in the paper: the posterior probability that the
object just revealed is the target, given the names and the data of the objects revealed so
far, *in their order*. -/
theorem hidden_target_ordered {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : (Fin n → α) → Fin n → ℝ) (hP : ∀ x j, 0 ≤ P x j) (hP1 : ∑ x, ∑ j, P x j = 1) :
    (∑ σ : Equiv.Perm (Fin n), ∑ x : Fin n → α,
        (∑ j, P x j) * ∏ k : Fin n, (1 - HiddenTarget.orderedPosterior P σ k x (σ k)))
      / (n.factorial : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ n := sorry

/-- **Proposition D.2(c)**: the ratio of the profile `μ*` is below `0.5998`. -/
theorem profile_ratio : Profile.R < 0.5998 := sorry

/-- **Proposition D.2(c)**, the six-digit values: `M = 0.518114`, `x(1) = 0.593135`,
`∫ π_b dμ* = 0.317335`, `L = 0.000040`, and `R(μ*) = 0.599764…`. -/
theorem profile_values :
    |Profile.M - 0.518114| ≤ 5e-7 ∧ |Profile.x1 - 0.593135| ≤ 5e-7 ∧
      |Profile.B - 0.317335| ≤ 5e-7 ∧ |Profile.L - 0.000040| ≤ 5e-7 ∧
      0.599764 < Profile.R ∧ Profile.R < 0.599765 := sorry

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
          0 ≤ Profile.pII s ∧ Profile.pII s ≤ Profile.vII s ∧ Profile.vII s ≤ s) := sorry

/-- **(D.4)**: the return `G(θ)` of a pair, with its two integrals written out. -/
theorem return_formula (u p v s : ℝ) :
    Profile.G u p v s
      = u * Profile.g u + (∫ t in u..p, Profile.g t)
        + (Profile.piA u p v s - Profile.piW u p v s) * Profile.g s
        - (∫ t in v..s, (1 - t + v) * Profile.g t) + Profile.piB u p v s := sorry
