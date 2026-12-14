# Lean certificate

This folder contains a [Lean 4](https://lean-lang.org) / [Mathlib](https://github.com/leanprover-community/mathlib4)
formalization of two parts of the paper *Edge-Weighted Online Matching in Random Order:
1 − 1/e Is Achievable, but Not by Greedy*:

1. **Lemma 1.5 (the hidden-target lemma), in full**, including the scalar inequalities of
   Appendix B.
2. **Proposition D.2, parts (a) and (c)**: the elementary feasibility facts of the explicit
   profile μ\*, and the value `R(μ*) = 0.599764… < 0.5998` that gives the constant of
   Theorem 1.4.

Lean checks every step of these proofs down to the axioms of its logic. No statement in this
folder is assumed, and no proof is left open.

## What is checked

The six theorems below are stated in [Challenge.lean](Challenge.lean) (statements only) and
proved in [Solution.lean](Solution.lean).

| Lean theorem | Statement in the paper |
|---|---|
| `hidden_target` | Lemma 1.5: for every joint law of the data `X_1, …, X_n` (finitely many values) and of the target `T ∈ [n]`, `E ∏_k (1 − p_k) ≤ (1 − 1/n)^n`. |
| `hidden_target_ordered` | The same, with `p_k` written as in the paper: the posterior given the names and the data of the revealed objects *in their order*. |
| `profile_ratio` | Proposition D.2: `R(μ*) < 0.5998`. |
| `profile_values` | Proposition D.2(c): `M = 0.518114`, `x(1) = 0.593135`, `∫ π_b dμ* = 0.317335`, `L = 0.000040`, each up to `5·10⁻⁷`, and `0.599764 < R(μ*) < 0.599765`. |
| `profile_feasible` | Proposition D.2(a): `w` is nonincreasing and `w ≥ 0.21`; both classes have nonnegative densities; `π_w ≥ 0.05`; all types satisfy `u ≤ p ≤ v ≤ s ≤ T`. |
| `return_formula` | Equation (D.4): the return `G(θ)` of a pair, with its two integrals. |

## What is not checked

- **Theorem 1.4 itself.** The paper only outlines the step from the idealized model to finite
  instances (Theorem D.5). What is certified here is the constant: the ratio of the profile
  μ\*, as a statement about explicit integrals.
- **Proposition D.2(b)**, the placement condition `x' − β_a − β_{a'} ≥ 6.9·10⁻⁴` on `[0, T]`
  and `x(T) ≤ 1 − q − 0.015`. It concerns the solution of the frontier equation (D.7) at all
  times and still rests on the numerical script `check/verify_profile.py`.
- **Lemma D.1 (per-pair form).** In [Profile/Defs.lean](RandomOrderCert/Profile/Defs.lean) the
  quantity `x(1)` is *defined* as `γ + ∫ (G − π_b) dμ*`. That this equals the value at time 1
  of the solution of the frontier equation is Lemma D.1, which has a short proof in the paper
  and is not formalized.
- Everything else in the paper (Theorems 1.1–1.3, Sections 3, 4 and 6, Appendices A and C).

## How to check it

Install [elan](https://lean-lang.org/install/manual/), the Lean version manager; it reads
[lean-toolchain](lean-toolchain) and fetches the right compiler. Then, in this folder:

```
lake exe cache get   # download a prebuilt Mathlib (about 7 GB on disk)
lake build           # compile and check this project
```

`lake build` takes about two minutes on a 16-core laptop (about 8 minutes of CPU time) and
ends with `Build completed successfully`. It fails if any proof is wrong, and
also if any of the six theorems depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`, the three standard axioms of Lean with classical logic:
[Solution.lean](Solution.lean) ends with an audit (`#print axioms` under `#guard_msgs`) that
is part of the build.

For an independent check, Lean ships two tools (they need `bubblewrap`, so Linux):

```
lake comparator      # about one minute
lake check           # much longer, see below
```

`lake comparator` reads [comparator.json](comparator.json). It verifies that each theorem of
`Solution.lean` states exactly what the theorem of the same name in `Challenge.lean` states,
replays the six theorems, with everything they depend on, in the Lean kernel inside a
sandbox, and rejects any axiom outside the three above. With `--paranoid` it also runs the
other kernels bundled with Lean. This check passes ("Your solution is okay!").

`lake check` replays everything the project imports, which is all of Mathlib. On our machine
it was still running after 25 minutes on one core, with about 7 GB of memory, and we stopped
it; we have not completed this check. For the six theorems, `lake comparator` is the relevant
check.

## What you have to trust

To be convinced of the six statements you need to read three short files, and nothing else:

- [Challenge.lean](Challenge.lean) (66 lines): the statements.
- [RandomOrderCert/HiddenTarget/Defs.lean](RandomOrderCert/HiddenTarget/Defs.lean) (77 lines):
  `cylinder`, `joint`, `posterior`, `revealed`, `noFlagProb`, and, for the second form of the
  lemma, `prefixEvent` and `orderedPosterior`.
- [RandomOrderCert/Profile/Defs.lean](RandomOrderCert/Profile/Defs.lean) (111 lines): the
  functions (D.3), (D.4), the profile μ\* of Section D.4, and `M`, `B`, `x1`, `L`, `R`.

Beyond that you trust the Lean kernel and Mathlib's definitions of the real numbers, of
finite sums, of the interval integral, and of `exp` and `log`. The proofs, the Python
scripts and the generated files do not have to be trusted or read.

Two remarks on how the paper is modelled.

- *Lemma 1.5.* All objects carry data in one finite type `α`; this is no restriction, since
  `α` may be the union of the ranges. The joint law is a function `P x j = Pr[X = x, T = j]`
  with `P ≥ 0` and total mass 1, the order is a permutation `σ` of `Fin n` with probability
  `1/n!`, and all probabilities are finite sums. A posterior whose conditioning event has
  probability zero is `0/0 = 0` in Lean; such events carry weight zero in the expectation.
- *Proposition D.2.* The measure μ\* is given by its two densities, and `∫ F dμ*` is the sum
  of two interval integrals (`Profile.integ`).

## Dictionary

| Paper | Lean | File |
|---|---|---|
| Lemma 1.5 | `HiddenTarget.hidden_target` | `HiddenTarget/Main.lean` |
| `p_k` given the ordered prefix equals the posterior given the revealed set | `orderedPosterior_eq` | `HiddenTarget/Ordered.lean` |
| Nondegeneracy (Section 5.1) | `hidden_target_pos`, `hidden_target_of_two_le` | `Prob/Nondeg.lean`, `Prob/Perturb.lean` |
| `f(S)`, recursion (5.2), `E ∏(1 − p_k) = ρⁿ M_n` | `f`, `f_rec`, `noFlagProb_eq` | `Prob/NoFlag.lean` |
| Steps 1 and 2 (Section 5.3) | `step_one`, `step_two`, `steps_identity` | `Prob/Steps12.lean` |
| Step 3: the potential, Claim 5.2 | `Pot`, `one_step`, `potential_chain` | `Prob/Potential.lean` |
| Step 4: decoupling and the pointwise comparison | `decouple`, `pointwise_core`, `pointwise_level` | `Prob/Potential.lean`, `Prob/Pointwise.lean` |
| `ψ_v`, `χ_v`, `α_v`, `β_v`, `𝓡_k` | `psi`, `chi`, `alpha`, `beta`, `Rk` | `Scalar/Defs.lean` |
| Lemma 5.1 | `psi_tangent`, `psi_perspective`, `chi_antitone` | `Scalar/Psi.lean` |
| Lemma 5.3 | `young`, `alpha_tangent`, `alpha_jensen`, `kap_add_mul_dpsi_nonneg` | `Scalar/Young.lean`, `Scalar/Psi.lean` |
| Lemma 5.4, `k ≥ 2` | `Rk_nonneg` | `Scalar/Main.lean` |
| Lemma 5.4, `k = 1` | `Rk_one` | `Scalar/FirstStep.lean` |
| Appendix B, the lower and the upper side | `lower_side`, `upper_side` | `Scalar/Lower.lean`, `Scalar/Upper.lean` |
| (D.3), (D.4), Section D.4, (D.10), (D.11) | `piW`, `piB`, `piA`, `G`, `w`, `rhoI`, `rhoII`, `L`, `R` | `Profile/Defs.lean` |
| Proposition D.2(a) | `w_antitone`, `w_ge`, `typeI_order`, `typeII_order`, `piW_I_ge`, `piW_II_ge`, `rhoI_nonneg`, `rhoII_nonneg` | `Profile/Feasible.lean` |
| Proposition D.2(c) | `values`, `R_bounds`, `R_lt` | `Profile/Main.lean` |

File names are relative to [RandomOrderCert/](RandomOrderCert/), and `Prob/`, `Scalar/` are
subfolders of [RandomOrderCert/HiddenTarget/](RandomOrderCert/HiddenTarget/).

`Scalar/` and `Prob/` follow Section 5 and Appendix B step by step. Three points differ from
the text.

- Lemmas 5.1 and 5.3 are formalized in the form in which the proof uses them: as tangent-line
  inequalities for `ψ_v`, for its perspective `a ψ_v(b/a)`, and for `α_v`, with the
  derivatives given by explicit formulas (`dpsi`, `chi`, `dalpha`), and not as statements
  about convexity and differentiability.

- The polynomial inequalities on the triangle `t/2 ≤ s ≤ t ≤ 1` that Appendix B proves by
  monotonicity arguments are proved in `Scalar/Certificates.lean` by positivity certificates
  (see below).
- For `k ≥ 2`, Lemma 5.4 is proved for all `q > 0`; the hypothesis `q ≤ 1` is not used.

## How the value of the profile is certified

`M`, `∫ π_b dμ*` and `∫ (G − π_b) dμ*` are integrals of functions of the form
`F · dn / π_w`, where `dn` and `π_w` are polynomials on each of 8 pieces (class I, and the
seven intervals of the label of class II), and `F` is `1`, `π_b`, or a combination of
exponentials with polynomial coefficients.

On each piece, in the variable `x ∈ [0, 1]`, two polynomials `Q_lo`, `Q_hi` are given with

`Q_lo · π_w ≤ (b − a) · dn · F ≤ Q_hi · π_w`   on `[0, 1]`,

so that the integral over the piece lies between `∫₀¹ Q_lo` and `∫₀¹ Q_hi`, which are rational
numbers. Each exponential is first replaced by its Taylor polynomial with 13 terms, with the
error bound `Real.exp_bound` of Mathlib. What remains is the nonnegativity of a polynomial on
`[0, 1]`, and its certificate is the list of its coefficients in the Bernstein basis
`xⁱ (1 − x)^(d−i)`, all of which are nonnegative. Lean verifies the identity with `ring` and
the sign with `positivity`.

The resulting enclosures (`Profile/Sum.lean`) have width below `10⁻⁸`:

```
0.5181135183 ≤ M ≤ 0.5181135231
0.3173352338 ≤ ∫ π_b dμ* ≤ 0.3173352382
-0.0389858763 ≤ ∫ (G − π_b) dμ* ≤ -0.0389858703
```

`γ = 1 − 1/e` comes from the same Taylor bound, and `L` from the logarithmic series
(`Real.abs_log_sub_add_sum_range_le`).

## Generated files

`RandomOrderCert/HiddenTarget/Scalar/Certificates.lean`, `RandomOrderCert/Profile/Pieces/*.lean`
and `RandomOrderCert/Profile/Sum.lean` are written by the scripts in [scripts/](scripts/):

```
python3 scripts/gen_certs.py      # certificates for Appendix B (exact arithmetic)
python3 scripts/gen_profile.py    # enclosures for Appendix D.4 (needs numpy and scipy)
```

Both run in a few seconds. The scripts search for the certificates; Lean checks whatever
they produce, so they are not part of what has to be trusted. `gen_profile.py` uses a
floating-point linear program and then verifies its rounded solution exactly; with a
different version of the solver it may produce different, equally valid polynomials.

## Versions

- Lean `v4.36.0` ([lean-toolchain](lean-toolchain)), Mathlib `v4.36.0`, commit `fc4f59e577fe`;
  all dependencies are pinned in [lake-manifest.json](lake-manifest.json).
- About 8,200 lines of Lean, of which about 3,800 are generated.
- There is no `sorry`, no `axiom` and no `native_decide` in `RandomOrderCert/` or in
  `Solution.lean`. The only `sorry`s are the six placeholders of `Challenge.lean`, which is
  not part of the default build.
