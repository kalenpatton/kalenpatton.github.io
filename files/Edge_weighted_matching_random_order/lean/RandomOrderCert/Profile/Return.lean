import RandomOrderCert.Profile.Defs

/-!
# The return `G(θ)` of a pair, (D.4)

`Profile.G` is defined with the two integrals of (D.4) already evaluated.  This file proves
the two evaluations, so that `G_eq` is (D.4) as it is displayed in the paper.
-/

namespace Profile

open MeasureTheory

lemma hasDerivAt_g (t : ℝ) : HasDerivAt g (g t) t := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (x - 1)) (Real.exp (t - 1) * 1) t :=
    ((hasDerivAt_id t).sub_const 1).exp
  rw [mul_one] at h
  exact h

lemma continuous_g' : Continuous g := by
  unfold g; fun_prop

/-- `∫_u^p g = g(p) - g(u)`. -/
theorem integral_g (u p : ℝ) : ∫ t in u..p, g t = g p - g u :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_g t)
    (continuous_g'.intervalIntegrable _ _)

/-- `∫_v^s (1 - t + v) g(t) dt = (1 + ν) g(s) - 2 g(v)`. -/
theorem integral_row (v s : ℝ) :
    ∫ t in v..s, (1 - t + v) * g t = (1 + nu v s) * g s - 2 * g v := by
  have hd : ∀ t ∈ Set.uIcc v s,
      HasDerivAt (fun t => (2 + v - t) * g t) ((1 - t + v) * g t) t := by
    intro t _
    have h : HasDerivAt (fun t => (2 + v - t) * g t) ((0 - 1) * g t + (2 + v - t) * g t) t :=
      ((hasDerivAt_const t (2 + v)).sub (hasDerivAt_id' t)).mul (hasDerivAt_g t)
    convert h using 1
    ring
  have hint : IntervalIntegrable (fun t => (1 - t + v) * g t) volume v s :=
    (Continuous.mul (by fun_prop) continuous_g').intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  unfold nu
  ring

/-- The return of a pair, exactly as in (D.4). -/
theorem G_eq (u p v s : ℝ) :
    G u p v s = u * g u + (∫ t in u..p, g t) + (piA u p v s - piW u p v s) * g s
      - (∫ t in v..s, (1 - t + v) * g t) + piB u p v s := by
  rw [integral_g, integral_row]
  rfl

end Profile
