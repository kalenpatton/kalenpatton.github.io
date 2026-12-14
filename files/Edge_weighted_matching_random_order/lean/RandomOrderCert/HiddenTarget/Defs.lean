import Mathlib

/-!
# The hidden-target lemma: the objects that occur in its statement

There are `n` objects, named by `Fin n`.  Object `j` carries the data `X j : α`, and
`T : Fin n` is the target.  The joint law of `(X, T)` is an arbitrary function

  `P x j = Pr[X = x, T = j]`,   `P x j ≥ 0`,   `∑ x, ∑ j, P x j = 1`.

The objects are revealed in the order `σ 0, σ 1, …` of a uniformly random permutation `σ`
that is independent of `(X, T)`.  After step `k` the observer knows the names
`σ 0, …, σ k` and the data of these objects.

Everything is finite, so all probabilities are finite sums and no measure theory is needed.
The definitions of this file are the only ones that occur in the statements of
`HiddenTarget.hidden_target` (the first five) and of its variant `hidden_target_ordered` in
`Solution.lean` (which uses `prefixEvent` and `orderedPosterior` instead of `posterior` and
`revealed`).
-/

open Finset

namespace HiddenTarget

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The data vectors `y` that agree with `x` on the objects in `S`: the event `X_S = x_S`. -/
def cylinder (S : Finset (Fin n)) (x : Fin n → α) : Finset (Fin n → α) :=
  univ.filter fun y => ∀ i ∈ S, y i = x i

/-- `joint P S x j = Pr[X_S = x_S and T = j]`. -/
def joint (P : (Fin n → α) → Fin n → ℝ) (S : Finset (Fin n)) (x : Fin n → α) (j : Fin n) : ℝ :=
  ∑ y ∈ cylinder S x, P y j

/-- `posterior P S x j = Pr[T = j | X_S = x_S]`, the posterior probability that object `j` is
the target, given the data of the objects in `S`.  (If the conditioning event has probability
zero, this is `0 / 0 = 0`; such `x` have probability zero and do not contribute below.) -/
noncomputable def posterior (P : (Fin n → α) → Fin n → ℝ) (S : Finset (Fin n)) (x : Fin n → α)
    (j : Fin n) : ℝ :=
  joint P S x j / ∑ i, joint P S x i

/-- The set `{σ 0, …, σ k}` of objects revealed up to and including step `k`. -/
def revealed (σ : Equiv.Perm (Fin n)) (k : Fin n) : Finset (Fin n) :=
  (Iic k).image σ

/-- The probability that no flag is raised: `E ∏_k (1 - p_k)`, where `p_k` is the posterior
probability, at step `k`, that the object `σ k` just revealed is the target.  The expectation
is over the uniformly random order `σ` (the average over all `n!` permutations) and over the
data `x`, which has probability `∑ j, P x j`. -/
noncomputable def noFlagProb (P : (Fin n → α) → Fin n → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), ∑ x : Fin n → α,
      (∑ j, P x j) * ∏ k : Fin n, (1 - posterior P (revealed σ k) x (σ k))) / (n.factorial : ℝ)

/-! ## The posterior given the ordered prefix, as in the statement of Lemma 1.5 -/

/-- The event that the order `τ` starts with `σ 0, …, σ k` and that the data `y` of these
objects agree with `x`. -/
def prefixEvent (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → α) (τ : Equiv.Perm (Fin n))
    (y : Fin n → α) : Prop :=
  ∀ i ≤ k, τ i = σ i ∧ y (τ i) = x (σ i)

instance (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → α) (τ : Equiv.Perm (Fin n))
    (y : Fin n → α) : Decidable (prefixEvent σ k x τ y) := by
  unfold prefixEvent; infer_instance

/-- `Pr[T = j | π_i = σ i and X_{π_i} = x_{σ i} for all i ≤ k]`: the probability of the event
`prefixEvent` together with `T = j`, divided by the probability of `prefixEvent`.  The order
`τ` has probability `1 / n!`, and `(X, T) = (y, i)` has probability `P y i`. -/
noncomputable def orderedPosterior (P : (Fin n → α) → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (k : Fin n) (x : Fin n → α) (j : Fin n) : ℝ :=
  (∑ τ : Equiv.Perm (Fin n), ∑ y : Fin n → α,
      if prefixEvent σ k x τ y then P y j / (n.factorial : ℝ) else 0) /
    (∑ τ : Equiv.Perm (Fin n), ∑ y : Fin n → α,
      if prefixEvent σ k x τ y then (∑ i, P y i) / (n.factorial : ℝ) else 0)

end HiddenTarget
