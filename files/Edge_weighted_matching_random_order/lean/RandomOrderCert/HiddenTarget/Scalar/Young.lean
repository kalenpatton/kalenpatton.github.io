import RandomOrderCert.HiddenTarget.Scalar.Psi

/-!
# The Young-type pair `(α_v, β_v)` (Lemma 5.3)

* `young`: `g u ≤ α_v(u) + β_v(g)` for `u ≤ 1` and `κ + v g ≥ 0`;
* `alpha_tangent`: the tangent-line inequality for `α_v` on `(-∞, 1]` (convexity);
* `alpha_jensen`: Jensen's inequality for `α_v` and finitely many points.
-/

namespace HiddenTarget
namespace Scalar

lemma alpha_of_neg {v u : ℝ} (h : u < 0) : alpha v u = kap * u ^ 2 / (kap + v - v * u) := by
  simp [alpha, h]

lemma alpha_of_nonneg {v u : ℝ} (h : 0 ≤ u) : alpha v u = 2 * u ^ 2 / (3 - u) := by
  simp [alpha, not_lt.mpr h]

lemma beta_of_neg {v g : ℝ} (h : g < 0) :
    beta v g = (kap + v) * g ^ 2 / (Real.sqrt kap + Real.sqrt (kap + v * g)) ^ 2 := by
  simp [beta, h]

lemma beta_of_nonneg {v g : ℝ} (h : 0 ≤ g) : beta v g = 3 / 8 * g ^ 2 := by
  simp [beta, not_lt.mpr h]

lemma kap_pos : (0 : ℝ) < kap := by norm_num [kap]

lemma alpha_nonneg {v u : ℝ} (hv0 : 0 ≤ v) (hu : u ≤ 1) : 0 ≤ alpha v u := by
  rcases lt_or_ge u 0 with h | h
  · rw [alpha_of_neg h]
    have : 0 < kap + v - v * u := by nlinarith [kap_pos, mul_nonneg hv0 (neg_nonneg.mpr h.le)]
    have := kap_pos
    positivity
  · rw [alpha_of_nonneg h]
    have : 0 < 3 - u := by linarith
    positivity

lemma beta_nonneg {v g : ℝ} (hv0 : 0 ≤ v) : 0 ≤ beta v g := by
  rcases lt_or_ge g 0 with h | h
  · rw [beta_of_neg h]
    have := kap_pos
    positivity
  · rw [beta_of_nonneg h]
    positivity

/-- The identity behind the case `g, u < 0` of the Young-type inequality.
Here `c = √κ`, `y = √(κ + v g)`, `E = κ + v - v u` and `σ = c + y`. -/
lemma young_identity (c y v g u E σ : ℝ) (hE : E ≠ 0) (hσ : σ ≠ 0) (eE : E = c ^ 2 + v - v * u)
    (eσ : σ = c + y) (hrel : y ^ 2 = c ^ 2 + v * g) :
    c ^ 2 * u ^ 2 / E + (c ^ 2 + v) * g ^ 2 / σ ^ 2 - g * u
      = (y * u * σ - (c ^ 2 + v) * g) ^ 2 / (σ ^ 2 * E) := by
  field_simp
  subst eE eσ
  linear_combination (-((c + y) ^ 2 * u ^ 2 - (c ^ 2 + v) * g * u)) * hrel

/-- The Young-type inequality (5.10). -/
theorem young {v u g : ℝ} (hv0 : 0 ≤ v) (hu : u ≤ 1) (hg : 0 ≤ kap + v * g) :
    g * u ≤ alpha v u + beta v g := by
  have hα := alpha_nonneg hv0 hu
  have hβ := beta_nonneg (g := g) hv0
  rcases lt_or_ge g 0 with hg0 | hg0 <;> rcases lt_or_ge u 0 with hu0 | hu0
  · -- `g < 0` and `u < 0`: the identity with a perfect square
    have hk := kap_pos
    obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = kap :=
      ⟨Real.sqrt kap, Real.sqrt_pos.mpr hk, Real.sq_sqrt hk.le⟩
    obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 ≤ y ∧ y ^ 2 = kap + v * g :=
      ⟨Real.sqrt (kap + v * g), Real.sqrt_nonneg _, Real.sq_sqrt hg⟩
    have hcs : Real.sqrt kap = c := by
      rw [← hc, Real.sqrt_sq hc0.le]
    have hys : Real.sqrt (kap + v * g) = y := by
      rw [← hy, Real.sqrt_sq hy0]
    have hσ : 0 < c + y := by linarith
    have hK : 0 < kap + v - v * u := by
      nlinarith [mul_nonneg hv0 (neg_nonneg.mpr hu0.le)]
    rw [alpha_of_neg hu0, beta_of_neg hg0, hcs, hys]
    have key : kap * u ^ 2 / (kap + v - v * u) + (kap + v) * g ^ 2 / (c + y) ^ 2 - g * u
        = (y * u * (c + y) - (kap + v) * g) ^ 2 / ((c + y) ^ 2 * (kap + v - v * u)) := by
      rw [← hc] at hy ⊢
      exact young_identity c y v g u _ _ (by rw [hc]; exact hK.ne') hσ.ne' rfl rfl hy
    have hpos : 0 ≤ (y * u * (c + y) - (kap + v) * g) ^ 2 / ((c + y) ^ 2 * (kap + v - v * u)) := by
      positivity
    linarith
  · -- `g < 0 ≤ u`
    have : g * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg0.le hu0
    linarith
  · -- `u < 0 ≤ g`
    have : g * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg0 hu0.le
    linarith
  · -- `0 ≤ g` and `0 ≤ u ≤ 1`
    rw [alpha_of_nonneg hu0, beta_of_nonneg hg0]
    have h3 : 0 < 3 - u := by linarith
    have h1 : 2 / 3 * u ^ 2 ≤ 2 * u ^ 2 / (3 - u) := by
      rw [le_div_iff₀ h3]
      nlinarith [sq_nonneg u, mul_nonneg hu0 (sq_nonneg u)]
    nlinarith [sq_nonneg (4 * u - 3 * g)]

/-! ## Convexity of `α_v` -/

/-- The slope of `α_v` (its derivative, as an explicit formula). -/
noncomputable def dalpha (v u : ℝ) : ℝ :=
  if u < 0 then kap * u * (2 * (kap + v) - v * u) / (kap + v - v * u) ^ 2
  else 2 * u * (6 - u) / (3 - u) ^ 2

lemma dalpha_of_neg {v u : ℝ} (h : u < 0) :
    dalpha v u = kap * u * (2 * (kap + v) - v * u) / (kap + v - v * u) ^ 2 := by
  simp [dalpha, h]

lemma dalpha_of_nonneg {v u : ℝ} (h : 0 ≤ u) : dalpha v u = 2 * u * (6 - u) / (3 - u) ^ 2 := by
  simp [dalpha, not_lt.mpr h]

/-- The gap between `u ↦ c u² / (A - B u)` and its tangent at `u`, evaluated at `u'`.
Here `E = A - B u` and `E' = A - B u'`. -/
lemma tangent_gap' (c A B u u' E E' : ℝ) (hE : E ≠ 0) (hE' : E' ≠ 0) (eE : E = A - B * u)
    (eE' : E' = A - B * u') :
    c * u' ^ 2 / E' - (c * u ^ 2 / E + c * u * (2 * A - B * u) / E ^ 2 * (u' - u))
      = c * A ^ 2 * (u' - u) ^ 2 / (E ^ 2 * E') := by
  field_simp
  subst eE eE'
  ring

/-- Tangent-line inequality for `α_v` on `(-∞, 1]`. -/
theorem alpha_tangent {v : ℝ} (hv0 : 0 ≤ v) {u u' : ℝ} (hu : u ≤ 1) (hu' : u' ≤ 1) :
    alpha v u + dalpha v u * (u' - u) ≤ alpha v u' := by
  have hk := kap_pos
  rcases lt_or_ge u 0 with h | h <;> rcases lt_or_ge u' 0 with h' | h'
  · -- both negative
    have hE : 0 < kap + v - v * u := by nlinarith [mul_nonneg hv0 (neg_nonneg.mpr h.le)]
    have hE' : 0 < kap + v - v * u' := by nlinarith [mul_nonneg hv0 (neg_nonneg.mpr h'.le)]
    have key := tangent_gap' kap (kap + v) v u u' _ _ hE.ne' hE'.ne' rfl rfl
    have hpos : 0 ≤ kap * (kap + v) ^ 2 * (u' - u) ^ 2
        / ((kap + v - v * u) ^ 2 * (kap + v - v * u')) := by positivity
    rw [alpha_of_neg h, alpha_of_neg h', dalpha_of_neg h]
    linarith
  · -- `u < 0 ≤ u'`
    have hE : 0 < kap + v - v * u := by nlinarith [mul_nonneg hv0 (neg_nonneg.mpr h.le)]
    have hα' := alpha_nonneg (v := v) hv0 hu'
    rw [alpha_of_neg h, dalpha_of_neg h]
    have hd : kap * u * (2 * (kap + v) - v * u) / (kap + v - v * u) ^ 2 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have : 0 < 2 * (kap + v) - v * u := by nlinarith [mul_nonneg hv0 (neg_nonneg.mpr h.le)]
      nlinarith [mul_pos hk this]
    have h1 : kap * u * (2 * (kap + v) - v * u) / (kap + v - v * u) ^ 2 * (u' - u)
        ≤ kap * u * (2 * (kap + v) - v * u) / (kap + v - v * u) ^ 2 * (0 - u) := by
      apply mul_le_mul_of_nonpos_left _ hd
      linarith
    have h2 : kap * u ^ 2 / (kap + v - v * u)
        + kap * u * (2 * (kap + v) - v * u) / (kap + v - v * u) ^ 2 * (0 - u)
        = -(kap * u ^ 2 * (kap + v) / (kap + v - v * u) ^ 2) := by
      field_simp
      ring
    have h3 : 0 ≤ kap * u ^ 2 * (kap + v) / (kap + v - v * u) ^ 2 := by positivity
    linarith
  · -- `u' < 0 ≤ u`
    have hE : 0 < 3 - u := by linarith
    have hα' := alpha_nonneg (v := v) hv0 hu'
    rw [alpha_of_nonneg h, dalpha_of_nonneg h]
    have hd : 0 ≤ 2 * u * (6 - u) / (3 - u) ^ 2 := by
      apply div_nonneg _ (sq_nonneg _)
      nlinarith
    have h1 : 2 * u * (6 - u) / (3 - u) ^ 2 * (u' - u)
        ≤ 2 * u * (6 - u) / (3 - u) ^ 2 * (0 - u) := by
      apply mul_le_mul_of_nonneg_left _ hd
      linarith
    have h2 : 2 * u ^ 2 / (3 - u) + 2 * u * (6 - u) / (3 - u) ^ 2 * (0 - u)
        = -(6 * u ^ 2 / (3 - u) ^ 2) := by
      field_simp
      ring
    have h3 : 0 ≤ 6 * u ^ 2 / (3 - u) ^ 2 := by positivity
    linarith
  · -- both nonnegative
    have hE : 0 < 3 - u := by linarith
    have hE' : 0 < 3 - u' := by linarith
    have key := tangent_gap' 2 3 1 u u' (3 - u) (3 - u') hE.ne' hE'.ne' (by ring) (by ring)
    have hpos : 0 ≤ 2 * (3 : ℝ) ^ 2 * (u' - u) ^ 2 / ((3 - u) ^ 2 * (3 - u')) := by positivity
    rw [alpha_of_nonneg h, alpha_of_nonneg h', dalpha_of_nonneg h]
    have e : 2 * u * (6 - u) / (3 - u) ^ 2 = 2 * u * (2 * 3 - 1 * u) / (3 - u) ^ 2 := by ring
    rw [e]
    linarith

/-- Jensen's inequality for `α_v` and finitely many points in `(-∞, 1]`. -/
theorem alpha_jensen {ι : Type*} {v : ℝ} (hv0 : 0 ≤ v) (s : Finset ι) (w u : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hu : ∀ i ∈ s, u i ≤ 1) :
    alpha v (∑ i ∈ s, w i * u i) ≤ ∑ i ∈ s, w i * alpha v (u i) := by
  set ū := ∑ i ∈ s, w i * u i with hū
  have hū1 : ū ≤ 1 := by
    calc ū ≤ ∑ i ∈ s, w i * 1 :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hu i hi) (hw i hi)
      _ = 1 := by simp [hw1]
  have h1 : ∀ i ∈ s, w i * (alpha v ū + dalpha v ū * (u i - ū)) ≤ w i * alpha v (u i) :=
    fun i hi => mul_le_mul_of_nonneg_left (alpha_tangent hv0 hū1 (hu i hi)) (hw i hi)
  have h2 := Finset.sum_le_sum h1
  have h3 : ∑ i ∈ s, w i * (alpha v ū + dalpha v ū * (u i - ū)) = alpha v ū := by
    have : ∀ i ∈ s, w i * (alpha v ū + dalpha v ū * (u i - ū))
        = (alpha v ū - dalpha v ū * ū) * w i + dalpha v ū * (w i * u i) := fun i _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hw1, ← hū]
    ring
  linarith

end Scalar
end HiddenTarget
