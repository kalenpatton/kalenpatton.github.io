import RandomOrderCert.Profile.Sum

/-!
# Proposition D.2(c): the value of the profile `μ*`

From the enclosures `encl_M`, `encl_B`, `encl_X` of the three integrals over `μ*` we derive
the six-digit values of `M`, `x(1)`, `∫ π_b dμ*` and `L` stated in Proposition D.2(c), and

  `0.599764 < R(μ*) < 0.599765`,   in particular   `R(μ*) < 0.5998`.

Here `x(1)` is *defined* by the per-pair form `γ + ∫ (G - π_b) dμ*` of Lemma D.1; see
`Profile/Defs.lean`.
-/

namespace Profile

/-- `γ = 1 - 1/e = 0.63212055…`. -/
theorem gam_bounds : 0.6321205585 ≤ gam ∧ gam ≤ 0.6321205589 := by
  have h := exp_taylor (y := -1) (by norm_num)
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  norm_num [expT, rho] at h1 h2
  unfold gam
  constructor <;> linarith

/-- `x(1) = 0.5931346…`. -/
theorem x1_bounds : 0.5931346821 ≤ x1 ∧ x1 ≤ 0.5931346886 := by
  obtain ⟨hg1, hg2⟩ := gam_bounds
  obtain ⟨hX1, hX2⟩ := encl_X
  unfold x1
  constructor <;> linarith

/-- The logarithmic series with three terms, for small `ζ ≥ 0`. -/
lemma log_series {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1 / 50) :
    |ζ + ζ ^ 2 / 2 + ζ ^ 3 / 3 + Real.log (1 - ζ)| ≤ ζ ^ 4 * (50 / 49) := by
  have hlt : |ζ| < 1 := by rw [abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 3
  have e : (∑ i ∈ Finset.range 3, ζ ^ (i + 1) / ((i : ℝ) + 1)) = ζ + ζ ^ 2 / 2 + ζ ^ 3 / 3 := by
    simp [Finset.sum_range_succ]
    ring
  rw [e, abs_of_nonneg h0] at h
  refine le_trans h ?_
  have h4 : 0 ≤ ζ ^ 4 := by positivity
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The reserve term: `L = 0.0000402…`. -/
theorem L_bounds : 0.0000402 ≤ L ∧ L ≤ 0.0000403 := by
  obtain ⟨hx1, hx2⟩ := x1_bounds
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 - x1 := ⟨_, rfl⟩
  have hy1 : 0.4068653 ≤ y := by linarith
  have hy2 : y ≤ 0.4068654 := by linarith
  have hL : L = 0.4126 * Real.log (0.4126 / y) - 0.4126 + y := by
    unfold L q
    rw [← hy, ite_eq_left (by linarith)]
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = 1 - y / 0.4126 := ⟨_, rfl⟩
  have hqζ : 0.4126 * ζ = 0.4126 - y := by rw [hζ]; ring
  have hζ1 : 0.013898 ≤ ζ := by linarith
  have hζ2 : ζ ≤ 0.013899 := by linarith
  have hζ0 : 0 ≤ ζ := by linarith
  have hlog : Real.log (0.4126 / y) = -Real.log (1 - ζ) := by
    have e1 : (0.4126 : ℝ) / y = (y / 0.4126)⁻¹ := (inv_div y 0.4126).symm
    have e2 : y / 0.4126 = 1 - ζ := by rw [hζ]; ring
    rw [e1, Real.log_inv, e2]
  have habs := log_series hζ0 (by linarith)
  rw [abs_le] at habs
  obtain ⟨ha1, ha2⟩ := habs
  have p2lo : (0.013898 : ℝ) ^ 2 ≤ ζ ^ 2 := pow_le_pow_left₀ (by norm_num) hζ1 2
  have p2hi : ζ ^ 2 ≤ (0.013899 : ℝ) ^ 2 := pow_le_pow_left₀ hζ0 hζ2 2
  have p3lo : (0.013898 : ℝ) ^ 3 ≤ ζ ^ 3 := pow_le_pow_left₀ (by norm_num) hζ1 3
  have p3hi : ζ ^ 3 ≤ (0.013899 : ℝ) ^ 3 := pow_le_pow_left₀ hζ0 hζ2 3
  have p4hi : ζ ^ 4 ≤ (0.013899 : ℝ) ^ 4 := pow_le_pow_left₀ hζ0 hζ2 4
  norm_num at p2lo p2hi p3lo p3hi p4hi
  rw [hL, hlog]
  constructor <;> linarith

/-- **Proposition D.2(c), the ratio.** -/
theorem R_bounds : 0.599764 < R ∧ R < 0.599765 := by
  obtain ⟨hM1, hM2⟩ := encl_M
  obtain ⟨hB1, hB2⟩ := encl_B
  obtain ⟨hx1, hx2⟩ := x1_bounds
  obtain ⟨hL1, hL2⟩ := L_bounds
  have hpos : 0 < 1 + M := by linarith
  unfold R
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-- **Proposition D.2(c), the six-digit values**: `M = 0.518114`, `x(1) = 0.593135`,
`∫ π_b dμ* = 0.317335` and `L = 0.000040`, each up to half a unit of the sixth digit. -/
theorem values :
    |M - 0.518114| ≤ 5e-7 ∧ |x1 - 0.593135| ≤ 5e-7 ∧ |B - 0.317335| ≤ 5e-7 ∧
      |L - 0.000040| ≤ 5e-7 := by
  obtain ⟨hM1, hM2⟩ := encl_M
  obtain ⟨hB1, hB2⟩ := encl_B
  obtain ⟨hx1, hx2⟩ := x1_bounds
  obtain ⟨hL1, hL2⟩ := L_bounds
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- **The constant of Theorem 1.4**: the ratio of the profile `μ*` is below `0.5998`. -/
theorem R_lt : R < 0.5998 := by
  have h := R_bounds.2
  linarith

end Profile
