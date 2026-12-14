import RandomOrderCert.HiddenTarget.Scalar.Defs

/-!
# The comparison function `ψ_v` (Lemma 5.1)

* `psi_tangent`: the tangent-line inequality `ψ_v(r) + ψ_v'(r) (r' - r) ≤ ψ_v(r')`;
* `psi_perspective`: the same inequality for the perspective `Φ_v(a, b) = a ψ_v(b / a)`;
* `chi_antitone`: `χ_v` is nonincreasing on `[0, ∞)`;
* `kap_add_mul_dpsi_nonneg`: `κ + v ψ_v'(r) ≥ 0` (the last assertion of Lemma 5.3).
-/

namespace HiddenTarget
namespace Scalar

/-! ## Coefficients -/

lemma Dv_of_le {v r : ℝ} (h : r ≤ 1) : Dv v r = 2 / 3 + 2 * v := by
  simp [Dv, h]

lemma Dv_of_gt {v r : ℝ} (h : 1 < r) :
    Dv v r = 2 + 4 / 3 * v + (3 / 2 - 13 / 14 * v) * (r - 1) := by
  simp [Dv, not_le.mpr h]

lemma dpsi_of_le {v r : ℝ} (h : r ≤ 1) : dpsi v r = 2 * (r - 1) / (2 / 3 + 2 * v) := by
  simp [dpsi, h]

lemma dpsi_of_gt {v r : ℝ} (h : 1 < r) :
    dpsi v r = (r - 1) / Dv v r * (2 - (3 / 2 - 13 / 14 * v) * ((r - 1) / Dv v r)) := by
  simp [dpsi, not_le.mpr h]

lemma Dv_pos {v r : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : 0 < Dv v r := by
  rcases le_or_gt r 1 with h | h
  · rw [Dv_of_le h]; linarith
  · rw [Dv_of_gt h]
    have h1 : 0 < r - 1 := by linarith
    have h2 : 0 < 3 / 2 - 13 / 14 * v := by linarith
    nlinarith [mul_pos h2 h1]

lemma psi_nonneg {v r : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : 0 ≤ psi v r :=
  div_nonneg (sq_nonneg _) (Dv_pos hv0 hv1).le

/-! ## Rational identities behind the tangent inequality -/

/-- The gap between `x ↦ x² / (W + U x)` and its tangent at `x`, evaluated at `x'`.
Here `D = W + U x` and `D' = W + U x'`. -/
lemma tangent_gap (W U x x' D D' : ℝ) (hD : D ≠ 0) (hD' : D' ≠ 0) (eD : D = W + U * x)
    (eD' : D' = W + U * x') :
    x' ^ 2 / D' - (x ^ 2 / D + x / D * (2 - U * (x / D)) * (x' - x))
      = W ^ 2 * (x' - x) ^ 2 / (D ^ 2 * D') := by
  field_simp
  subst eD eD'
  ring

/-- Tangent-line inequality for `ψ_v`: convexity, with the explicit slope `dpsi`. -/
theorem psi_tangent {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (r r' : ℝ) :
    psi v r + dpsi v r * (r' - r) ≤ psi v r' := by
  have hV : 0 < 2 / 3 + 2 * v := by linarith
  have hU : 0 < 3 / 2 - 13 / 14 * v := by linarith
  have hW : 0 < 2 + 4 / 3 * v := by linarith
  rcases le_or_gt r 1 with hr | hr <;> rcases le_or_gt r' 1 with hr' | hr'
  · -- both on the lower side
    have key : psi v r' - (psi v r + dpsi v r * (r' - r)) = (r' - r) ^ 2 / (2 / 3 + 2 * v) := by
      rw [psi, psi, dpsi_of_le hr, Dv_of_le hr, Dv_of_le hr']
      field_simp
      ring
    have : 0 ≤ (r' - r) ^ 2 / (2 / 3 + 2 * v) := by positivity
    linarith
  · -- `r ≤ 1 < r'`
    have h1 : psi v r + dpsi v r * (r' - r) = (r - 1) * (2 * r' - r - 1) / (2 / 3 + 2 * v) := by
      rw [psi, dpsi_of_le hr, Dv_of_le hr]
      field_simp
      ring
    have h2 : (r - 1) * (2 * r' - r - 1) / (2 / 3 + 2 * v) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hV.le
      nlinarith
    have h3 : 0 ≤ psi v r' := psi_nonneg hv0 hv1
    linarith
  · -- `r' ≤ 1 < r`
    have hDeq := Dv_of_gt (v := v) hr
    have hD : 0 < Dv v r := Dv_pos hv0 hv1
    have hx : 0 < r - 1 := by linarith
    rw [psi, dpsi_of_gt hr]
    generalize Dv v r = D at hDeq hD ⊢
    have h1 : (r - 1) ^ 2 / D
          + (r - 1) / D * (2 - (3 / 2 - 13 / 14 * v) * ((r - 1) / D)) * (r' - r)
        = ((r - 1) ^ 2 * D + (r - 1) * (2 * D - (3 / 2 - 13 / 14 * v) * (r - 1)) * (r' - r))
            / D ^ 2 := by
      field_simp
    have h2 : ((r - 1) ^ 2 * D + (r - 1) * (2 * D - (3 / 2 - 13 / 14 * v) * (r - 1)) * (r' - r))
        / D ^ 2 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg D)
      have h3 : 0 < 2 * D - (3 / 2 - 13 / 14 * v) * (r - 1) := by
        rw [hDeq]; nlinarith [mul_pos hU hx]
      have h4 : (r - 1) * (2 * D - (3 / 2 - 13 / 14 * v) * (r - 1)) * (r' - r)
          ≤ (r - 1) * (2 * D - (3 / 2 - 13 / 14 * v) * (r - 1)) * (-(r - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_pos hx h3).le
        linarith
      have h5 : (r - 1) ^ 2 * D + (r - 1) * (2 * D - (3 / 2 - 13 / 14 * v) * (r - 1)) * (-(r - 1))
          = -((r - 1) ^ 2 * (2 + 4 / 3 * v)) := by
        rw [hDeq]; ring
      have h6 : 0 ≤ (r - 1) ^ 2 * (2 + 4 / 3 * v) := by positivity
      linarith
    have h3 : 0 ≤ psi v r' := psi_nonneg hv0 hv1
    linarith
  · -- both on the upper side
    have hx : 0 < r - 1 := by linarith
    have hx' : 0 < r' - 1 := by linarith
    have hD : 0 < 2 + 4 / 3 * v + (3 / 2 - 13 / 14 * v) * (r - 1) := by
      nlinarith [mul_pos hU hx]
    have hD' : 0 < 2 + 4 / 3 * v + (3 / 2 - 13 / 14 * v) * (r' - 1) := by
      nlinarith [mul_pos hU hx']
    have key := tangent_gap (2 + 4 / 3 * v) (3 / 2 - 13 / 14 * v) (r - 1) (r' - 1) _ _
      hD.ne' hD'.ne' rfl rfl
    have hpos : 0 ≤ (2 + 4 / 3 * v) ^ 2 * (r' - 1 - (r - 1)) ^ 2
        / ((2 + 4 / 3 * v + (3 / 2 - 13 / 14 * v) * (r - 1)) ^ 2
            * (2 + 4 / 3 * v + (3 / 2 - 13 / 14 * v) * (r' - 1))) := by positivity
    rw [psi, psi, dpsi_of_gt hr, Dv_of_gt hr, Dv_of_gt hr']
    have e : r' - r = r' - 1 - (r - 1) := by ring
    rw [e]
    linarith

/-- The perspective `Φ_v(a, b) = a ψ_v(b / a)` lies above its tangent planes; the partial
derivatives are `χ_v(b / a)` and `ψ_v'(b / a)`. -/
theorem psi_perspective {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {a a' : ℝ} (ha : 0 < a)
    (ha' : 0 < a') (b b' : ℝ) :
    a * psi v (b / a) + chi v (b / a) * (a' - a) + dpsi v (b / a) * (b' - b)
      ≤ a' * psi v (b' / a') := by
  have h := psi_tangent hv0 hv1 (b / a) (b' / a')
  have h' := mul_le_mul_of_nonneg_left h ha'.le
  have e : a * psi v (b / a) + chi v (b / a) * (a' - a) + dpsi v (b / a) * (b' - b)
      = a' * (psi v (b / a) + dpsi v (b / a) * (b' / a' - b / a)) := by
    rw [chi]
    field_simp
    ring
  rw [e]
  exact h'

/-! ## Monotonicity of `χ_v` and the range of `ψ_v'` -/

lemma chi_of_le {v r : ℝ} (hv0 : 0 ≤ v) (h : r ≤ 1) : chi v r = (1 - r ^ 2) / (2 / 3 + 2 * v) := by
  have hV : 0 < 2 / 3 + 2 * v := by linarith
  rw [chi, psi, dpsi_of_le h, Dv_of_le h]
  field_simp
  ring

lemma chi_of_gt {v r : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (h : 1 < r) :
    chi v r = -((r - 1) / Dv v r * (2 + (1 / 2 + 95 / 42 * v) * ((r - 1) / Dv v r))) := by
  have hD : 0 < Dv v r := Dv_pos hv0 hv1
  have hDeq := Dv_of_gt (v := v) h
  rw [chi, psi, dpsi_of_gt h]
  set D := Dv v r with hDdef
  field_simp
  rw [hDeq]
  ring

lemma dpsi_nonneg_of_gt {v r : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (h : 1 < r) : 0 ≤ dpsi v r := by
  have hD : 0 < Dv v r := Dv_pos hv0 hv1
  have hDeq := Dv_of_gt (v := v) h
  have hx : 0 < r - 1 := by linarith
  have hU : 0 < 3 / 2 - 13 / 14 * v := by linarith
  rw [dpsi_of_gt h]
  apply mul_nonneg (div_nonneg hx.le hD.le)
  have : (3 / 2 - 13 / 14 * v) * ((r - 1) / Dv v r) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hD, hDeq]
    nlinarith
  linarith

/-- `χ_v` is nonincreasing on `[0, ∞)`. -/
theorem chi_antitone {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {r r' : ℝ} (hr : 0 ≤ r)
    (hrr' : r ≤ r') : chi v r' ≤ chi v r := by
  have hV : 0 < 2 / 3 + 2 * v := by linarith
  have hU : 0 < 3 / 2 - 13 / 14 * v := by linarith
  have hW : 0 < 2 + 4 / 3 * v := by linarith
  rcases le_or_gt r' 1 with hr' | hr'
  · -- both on the lower side
    have hr1 : r ≤ 1 := le_trans hrr' hr'
    rw [chi_of_le hv0 hr', chi_of_le hv0 hr1]
    apply div_le_div_of_nonneg_right _ hV.le
    nlinarith
  · have hD' : 0 < Dv v r' := Dv_pos hv0 hv1
    have hx' : 0 < r' - 1 := by linarith
    have hneg : chi v r' ≤ 0 := by
      rw [chi_of_gt hv0 hv1 hr']
      have : 0 ≤ (r' - 1) / Dv v r' := div_nonneg hx'.le hD'.le
      have h2 : 0 ≤ (r' - 1) / Dv v r' * (2 + (1 / 2 + 95 / 42 * v) * ((r' - 1) / Dv v r')) := by
        positivity
      linarith
    rcases le_or_gt r 1 with hr1 | hr1
    · -- `r ≤ 1 < r'`
      have : 0 ≤ chi v r := by
        rw [chi_of_le hv0 hr1]
        apply div_nonneg _ hV.le
        nlinarith
      linarith
    · -- both on the upper side
      have hD : 0 < Dv v r := Dv_pos hv0 hv1
      have hx : 0 < r - 1 := by linarith
      rw [chi_of_gt hv0 hv1 hr', chi_of_gt hv0 hv1 hr1]
      have hω : 0 ≤ (r - 1) / Dv v r := div_nonneg hx.le hD.le
      have hωω' : (r - 1) / Dv v r ≤ (r' - 1) / Dv v r' := by
        rw [div_le_div_iff₀ hD hD', Dv_of_gt hr1, Dv_of_gt hr']
        nlinarith
      generalize (r - 1) / Dv v r = ω at hω hωω' ⊢
      generalize (r' - 1) / Dv v r' = ω' at hωω' ⊢
      have hV' : 0 ≤ 1 / 2 + 95 / 42 * v := by linarith
      have h1 : 0 ≤ (ω' - ω) * (2 + (1 / 2 + 95 / 42 * v) * (ω + ω')) := by
        apply mul_nonneg (by linarith)
        have : 0 ≤ (1 / 2 + 95 / 42 * v) * (ω + ω') := mul_nonneg hV' (by linarith)
        linarith
      nlinarith

/-- For `r ≤ 1` we have `κ + v ψ_v'(r) ≥ κ r`, eq. (B.2). -/
theorem kap_mul_le {v r : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hr : r ≤ 1) :
    kap * r ≤ kap + v * dpsi v r := by
  have hV : 0 < 2 / 3 + 2 * v := by linarith
  rw [dpsi_of_le hr, kap]
  have h : v * (2 * (r - 1) / (2 / 3 + 2 * v)) = 2 * v * (r - 1) / (2 / 3 + 2 * v) := by ring
  rw [h, ← sub_nonneg]
  have e : 3 / 4 + 2 * v * (r - 1) / (2 / 3 + 2 * v) - 3 / 4 * r
      = (1 - r) * (1 / 2 - v / 2) / (2 / 3 + 2 * v) := by
    field_simp
    ring
  rw [e]
  apply div_nonneg _ hV.le
  apply mul_nonneg <;> linarith

/-- The range of `ψ_v'`: `κ + v ψ_v'(r) ≥ 0` for `r ≥ 0` (Lemma 5.3). -/
theorem kap_add_mul_dpsi_nonneg {v r : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hr : 0 ≤ r) :
    0 ≤ kap + v * dpsi v r := by
  rcases le_or_gt r 1 with h | h
  · have := kap_mul_le hv0 hv1 h
    have : 0 ≤ kap * r := mul_nonneg (by norm_num [kap]) hr
    linarith
  · have := dpsi_nonneg_of_gt hv0 hv1 h
    have : 0 ≤ v * dpsi v r := mul_nonneg hv0 this
    have : (0 : ℝ) ≤ kap := by norm_num [kap]
    linarith

end Scalar
end HiddenTarget
