import RandomOrderCert.HiddenTarget.Scalar.Young
import RandomOrderCert.HiddenTarget.Scalar.Certificates

/-!
# The scalar inequality for `k ≥ 2`: the lower side `0 < r ≤ 1` (Appendix B)

Throughout, `t / 2 ≤ s < t ≤ 1`.  On the lower side `V = 2/3 + 2 s`, `V_t = 2/3 + 2 t`,
`Λ = V + (1 - s) = 5/3 + s`, and

* `a = 17 / (7 V_t) = 51 / (14 + 42 t)`, entered as a variable with `a * (14 + 42 t) = 51`;
* `Q = (1 - s) (2/3 + s/2) / t`, entered as a variable with `Q * t = (1 - s) (2/3 + s/2)`.

The quantity `F` of (B.4) is `a V + Q r - (Λ + (1 - s) r) z + (2 t + r) / (3 - u) z²` with
`u = (1 - r) z / V`.
-/

namespace HiddenTarget
namespace Scalar

open Cert

/-! ## Generic facts -/

/-- A quadratic `a x² - b x + c` with `a > 0` and `b² ≤ 4 a c` is nonnegative. -/
lemma quad_nonneg {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 4 * a * c) (x : ℝ) :
    0 ≤ a * x ^ 2 - b * x + c := by
  have e : 4 * a * (a * x ^ 2 - b * x + c) = (2 * a * x - b) ^ 2 + (4 * a * c - b ^ 2) := by ring
  have h : 0 ≤ 4 * a * (a * x ^ 2 - b * x + c) := by
    rw [e]
    have := sq_nonneg (2 * a * x - b)
    linarith
  have h4 : 0 < 4 * a := by linarith
  exact (mul_nonneg_iff_of_pos_left h4).mp h

/-- The Cauchy–Schwarz step of the sufficient condition. -/
lemma quad_form_nonneg {A Q L c e r z : ℝ} (hA : 0 < A) (hQ : 0 < Q) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (h : L ^ 2 / A + c ^ 2 / Q ≤ 4 * e) :
    0 ≤ A + Q * r - (L + c * r) * z + e * z ^ 2 := by
  have key : A + Q * r - (L + c * r) * z + e * z ^ 2
      = (2 * A - L * z) ^ 2 / (4 * A) + r * ((2 * Q - c * z) ^ 2 / (4 * Q))
        + (e - L ^ 2 / A / 4 - r * (c ^ 2 / Q) / 4) * z ^ 2 := by
    field_simp
    ring
  rw [key]
  have h1 : 0 ≤ c ^ 2 / Q := by positivity
  have h2 : r * (c ^ 2 / Q) ≤ c ^ 2 / Q := by nlinarith
  have h3 : 0 ≤ e - L ^ 2 / A / 4 - r * (c ^ 2 / Q) / 4 := by linarith
  have h4 : 0 ≤ (2 * A - L * z) ^ 2 / (4 * A) := by positivity
  have h5 : 0 ≤ r * ((2 * Q - c * z) ^ 2 / (4 * Q)) := by positivity
  have h6 := mul_nonneg h3 (sq_nonneg z)
  linarith

/-- A Möbius function `r ↦ (a + r) / (d + c r)` with `c (d - a c) ≥ 0` lies above its chords:
the explicit gap. -/
lemma mobius_chord (a c d r r0 E E0 E1 : ℝ) (hE : E ≠ 0) (hE0 : E0 ≠ 0) (hE1 : E1 ≠ 0)
    (eE : E = d + c * r) (eE0 : E0 = d + c * r0) (eE1 : E1 = d + c) :
    (1 - r0) * ((a + r) / E) - (1 - r) * ((a + r0) / E0) - (r - r0) * ((a + 1) / E1)
      = (r - r0) * (1 - r) * (1 - r0) * c * (d - a * c) / (E * E0 * E1) := by
  field_simp
  subst eE eE0 eE1
  ring

/-! ## The sufficient condition -/

/-- `F ≥ 0` when the coefficient of `z²` is at least `(1 + 2 t) / 3`. -/
lemma suff_cond {s t a Q r z : ℝ} (hts : t / 2 ≤ s) (hst : s < t) (ht1 : t ≤ 1)
    (ha : a * (14 + 42 * t) = 51) (hQ : Q * t = (1 - s) * (2 / 3 + s / 2))
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ a * (2 / 3 + 2 * s) + Q * r - (5 / 3 + s + (1 - s) * r) * z + (1 + 2 * t) / 3 * z ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hc : 0 < 1 - s := by linarith
  have hE : 0 < 14 + 42 * t := by linarith
  have ha0 : 0 < a := by
    by_contra hcon
    have : a * (14 + 42 * t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) hE.le
    linarith
  have hQ0 : 0 < Q := by
    by_contra hcon
    have h1 : Q * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) ht0.le
    have h2 : 0 < (1 - s) * (2 / 3 + s / 2) := mul_pos hc (by linarith)
    linarith
  have hA : 0 < a * (2 / 3 + 2 * s) := mul_pos ha0 (by linarith)
  apply quad_form_nonneg hA hQ0 hr0 hr1
  rw [div_add_div _ _ hA.ne' hQ0.ne', div_le_iff₀ (mul_pos hA hQ0)]
  have hp := pS_nonneg ht1 hst.le (by linarith)
  have key : (4 * ((1 + 2 * t) / 3) * (a * (2 / 3 + 2 * s) * Q)
        - ((5 / 3 + s) ^ 2 * Q + a * (2 / 3 + 2 * s) * (1 - s) ^ 2)) * (t * (14 + 42 * t))
      = 3 * (1 - s) * pS s t := by
    unfold pS
    linear_combination (4 * ((1 + 2 * t) / 3) * (2 / 3 + 2 * s) * (Q * t)
        - (2 / 3 + 2 * s) * (1 - s) ^ 2 * t) * ha
      + (204 * ((1 + 2 * t) / 3) * (2 / 3 + 2 * s) - (5 / 3 + s) ^ 2 * (14 + 42 * t)) * hQ
  have h3 : 0 ≤ 3 * (1 - s) * pS s t := by positivity
  rw [← key] at h3
  have := (mul_nonneg_iff_of_pos_right (mul_pos ht0 hE)).mp h3
  linarith

/-! ## The boundary `r = 0` -/

/-- `P(u) = 3a - (a + 3Λ) u + (Λ + 2 t V) u² ≥ 0` on `[0, 1]`. -/
lemma boundary_r0 {s t a u : ℝ} (hts : t / 2 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) (ht0 : 0 < t)
    (ha : a * (14 + 42 * t) = 51) (hu1 : u ≤ 1) :
    0 ≤ 3 * a - (a + 3 * (5 / 3 + s)) * u + (5 / 3 + s + 2 * t * (2 / 3 + 2 * s)) * u ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hE : 0 < 14 + 42 * t := by linarith
  have hlead : 0 < 5 / 3 + s + 2 * t * (2 / 3 + 2 * s) := by positivity
  rcases le_total t (1 / 2) with h | h
  · have h1 := pB0a1_nonneg h hst (by linarith)
    have h2 := pB0a2_nonneg h hst (by linarith)
    have e1 : (a + (5 / 3 + s) - 4 * t * (2 / 3 + 2 * s)) * (14 + 42 * t) = pB0a1 s t := by
      unfold pB0a1
      linear_combination ha
    have e2 : (a - (5 / 3 + s) + t * (2 / 3 + 2 * s)) * (14 + 42 * t) = pB0a2 s t := by
      unfold pB0a2
      linear_combination ha
    rw [← e1] at h1
    rw [← e2] at h2
    have k1 := (mul_nonneg_iff_of_pos_right hE).mp h1
    have k2 := (mul_nonneg_iff_of_pos_right hE).mp h2
    have e : 3 * a - (a + 3 * (5 / 3 + s)) * u + (5 / 3 + s + 2 * t * (2 / 3 + 2 * s)) * u ^ 2
        = 2 * (a - (5 / 3 + s) + t * (2 / 3 + 2 * s))
          + (1 - u) * ((a + (5 / 3 + s) - 4 * t * (2 / 3 + 2 * s))
              + (5 / 3 + s + 2 * t * (2 / 3 + 2 * s)) * (1 - u)) := by ring
    rw [e]
    have hu' : 0 ≤ 1 - u := by linarith
    have := mul_nonneg hu' (add_nonneg k1 (mul_nonneg hlead.le hu'))
    linarith
  · have h1 := pB0b_nonneg h ht1 hst (by linarith)
    have e1 : (24 * a * t * (2 / 3 + 2 * s) - (3 * (5 / 3 + s) - a) ^ 2) * (14 + 42 * t) ^ 2
        = pB0b s t := by
      unfold pB0b
      linear_combination (24 * t * (2 / 3 + 2 * s) * (14 + 42 * t) + 6 * (5 / 3 + s) * (14 + 42 * t)
        - 51 - a * (14 + 42 * t)) * ha
    rw [← e1] at h1
    have k := (mul_nonneg_iff_of_pos_right (pow_pos hE 2)).mp h1
    have := quad_nonneg (a := 5 / 3 + s + 2 * t * (2 / 3 + 2 * s)) (b := a + 3 * (5 / 3 + s))
      (c := 3 * a) hlead (by linarith) u
    linarith

/-! ## The boundary `u = 1` -/

lemma boundary_u1_identity (t a Q V L c z : ℝ) (hz : z ≠ 0) (hLc : L + c = 8 / 3) :
    a * V + Q * (1 - V / z) - (L + c * (1 - V / z)) * z + (2 * t + (1 - V / z)) / 2 * z ^ 2
      = V * (a - L + t * V)
        + (z - V) * (((t + 1 / 2) * z ^ 2 - (8 / 3 - t * V) * z + Q) / z) := by
  have hL : L = 8 / 3 - c := by linarith
  subst hL
  field_simp
  ring

/-- `F ≥ 0` at `u = 1`, that is, at `r = 1 - V / z` with `z ≥ V`. -/
lemma boundary_u1 {s t a Q z : ℝ} (hts : t / 2 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) (ht0 : 0 < t)
    (ha : a * (14 + 42 * t) = 51) (hQ : Q * t = (1 - s) * (2 / 3 + s / 2))
    (hz : 2 / 3 + 2 * s ≤ z) :
    0 ≤ a * (2 / 3 + 2 * s) + Q * (1 - (2 / 3 + 2 * s) / z)
        - (5 / 3 + s + (1 - s) * (1 - (2 / 3 + 2 * s) / z)) * z
        + (2 * t + (1 - (2 / 3 + 2 * s) / z)) / 2 * z ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hV : 0 < 2 / 3 + 2 * s := by linarith
  have hz0 : 0 < z := by linarith
  rw [boundary_u1_identity t a Q (2 / 3 + 2 * s) (5 / 3 + s) (1 - s) z hz0.ne' (by ring)]
  have hP := boundary_r0 hts hst ht1 ht0 ha (u := 1) le_rfl
  have h1 : 0 ≤ a - (5 / 3 + s) + t * (2 / 3 + 2 * s) := by linarith
  have hp := pB1_nonneg ht1 hst (by linarith)
  have e : t * (4 * (t + 1 / 2) * Q - (8 / 3 - t * (2 / 3 + 2 * s)) ^ 2) = pB1 s t := by
    unfold pB1
    linear_combination (4 * t + 2) * hQ
  rw [← e] at hp
  have hdisc := (mul_nonneg_iff_of_pos_left ht0).mp hp
  have hq := quad_nonneg (a := t + 1 / 2) (b := 8 / 3 - t * (2 / 3 + 2 * s)) (c := Q)
    (by linarith) (by linarith) z
  have h2 : 0 ≤ (z - (2 / 3 + 2 * s))
      * (((t + 1 / 2) * z ^ 2 - (8 / 3 - t * (2 / 3 + 2 * s)) * z + Q) / z) :=
    mul_nonneg (by linarith) (div_nonneg hq hz0.le)
  have h3 := mul_nonneg hV.le h1
  linarith

/-! ## Reduction to the boundary -/

/-- One chord step: for fixed `z`, the quantity `F` is concave in `r` on `[r0, 1]` when
`(1 + 2 t) c ≤ 3`, so it is nonnegative there if it is nonnegative at both ends. -/
lemma chord_step {A Q L cs t c z r r0 : ℝ} (hc : 0 ≤ c) (hdac : (1 + 2 * t) * c ≤ 3)
    (h01 : r0 < 1) (hr : r0 ≤ r) (hr1 : r ≤ 1) (hu0 : (1 - r0) * c ≤ 1)
    (F0 : 0 ≤ A + Q * r0 - (L + cs * r0) * z + (2 * t + r0) / (3 - (1 - r0) * c) * z ^ 2)
    (F1 : 0 ≤ A + Q - (L + cs) * z + (2 * t + 1) / 3 * z ^ 2) :
    0 ≤ A + Q * r - (L + cs * r) * z + (2 * t + r) / (3 - (1 - r) * c) * z ^ 2 := by
  have hE0 : 0 < 3 - (1 - r0) * c := by linarith
  have hE : 0 < 3 - (1 - r) * c := by
    have : (1 - r) * c ≤ (1 - r0) * c := mul_le_mul_of_nonneg_right (by linarith) hc
    linarith
  have gap := mobius_chord (2 * t) c (3 - c) r r0 (3 - (1 - r) * c) (3 - (1 - r0) * c) 3
    hE.ne' hE0.ne' (by norm_num) (by ring) (by ring) (by ring)
  have hgap : 0 ≤ (r - r0) * (1 - r) * (1 - r0) * c * (3 - c - 2 * t * c)
      / ((3 - (1 - r) * c) * (3 - (1 - r0) * c) * 3) := by
    apply div_nonneg _ (mul_pos (mul_pos hE hE0) (by norm_num)).le
    have h1 : 0 ≤ r - r0 := by linarith
    have h2 : 0 ≤ 1 - r := by linarith
    have h3 : 0 ≤ 1 - r0 := by linarith
    have h4 : 0 ≤ 3 - c - 2 * t * c := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) hc) h4
  have key : (1 - r0) * (A + Q * r - (L + cs * r) * z + (2 * t + r) / (3 - (1 - r) * c) * z ^ 2)
      = (1 - r) * (A + Q * r0 - (L + cs * r0) * z + (2 * t + r0) / (3 - (1 - r0) * c) * z ^ 2)
        + (r - r0) * (A + Q - (L + cs) * z + (2 * t + 1) / 3 * z ^ 2)
        + z ^ 2 * ((1 - r0) * ((2 * t + r) / (3 - (1 - r) * c))
            - (1 - r) * ((2 * t + r0) / (3 - (1 - r0) * c)) - (r - r0) * ((2 * t + 1) / 3)) := by
    ring
  have h : 0 ≤ (1 - r0)
      * (A + Q * r - (L + cs * r) * z + (2 * t + r) / (3 - (1 - r) * c) * z ^ 2) := by
    rw [key, gap]
    have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - r) F0
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ r - r0) F1
    have h3 := mul_nonneg (sq_nonneg z) hgap
    linarith
  exact (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 1 - r0)).mp h

lemma F_r0_identity (t a V L c E : ℝ) (hE : E ≠ 0) (eE : E = 3 - c) :
    a * V - L * (c * V) + 2 * t / E * (c * V) ^ 2
      = V * (3 * a - (a + 3 * L) * c + (L + 2 * t * V) * c ^ 2) / E := by
  have hc : c = 3 - E := by linarith
  subst hc
  field_simp
  ring

/-- The inequality (B.4): `F ≥ 0` for `r ∈ [0, 1]` and `z ≥ 0` with `u = (1 - r) z / V ≤ 1`. -/
theorem F_nonneg {s t a Q r z : ℝ} (hts : t / 2 ≤ s) (hst : s < t) (ht1 : t ≤ 1)
    (ha : a * (14 + 42 * t) = 51) (hQ : Q * t = (1 - s) * (2 / 3 + s / 2))
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz : 0 ≤ z) (hu : (1 - r) * z ≤ 2 / 3 + 2 * s) :
    0 ≤ a * (2 / 3 + 2 * s) + Q * r - (5 / 3 + s + (1 - s) * r) * z
        + (2 * t + r) / (3 - (1 - r) * (z / (2 / 3 + 2 * s))) * z ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hV : 0 < 2 / 3 + 2 * s := by linarith
  obtain ⟨c, hc_def⟩ : ∃ c, c = z / (2 / 3 + 2 * s) := ⟨_, rfl⟩
  rw [← hc_def]
  have hc0 : 0 ≤ c := by rw [hc_def]; exact div_nonneg hz hV.le
  have hzc : z = c * (2 / 3 + 2 * s) := by rw [hc_def]; field_simp
  have huc : (1 - r) * c ≤ 1 := by
    have h1 : (1 - r) * c * (2 / 3 + 2 * s) ≤ 1 * (2 / 3 + 2 * s) := by
      rw [mul_assoc, ← hzc]; linarith
    exact le_of_mul_le_mul_right h1 hV
  have hS1 := suff_cond hts hst ht1 ha hQ (r := 1) (z := z) zero_le_one le_rfl
  rcases le_or_gt 3 ((1 + 2 * t) * c) with h | h
  · -- the coefficient of `z²` is at least `(1 + 2 t) / 3`
    have hE : 0 < 3 - (1 - r) * c := by linarith
    have hcoef : (1 + 2 * t) / 3 ≤ (2 * t + r) / (3 - (1 - r) * c) := by
      rw [div_le_div_iff₀ (by norm_num) hE]
      nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 h)]
    have hS := suff_cond hts hst ht1 ha hQ (z := z) hr0 hr1
    have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg z)
    linarith
  · rcases le_or_gt c 1 with hc1 | hc1
    · -- the other end of the segment is `r = 0`
      have hP := boundary_r0 hts hst.le ht1 ht0 ha (u := c) hc1
      have h3c : 0 < 3 - c := by linarith
      have F0 : 0 ≤ a * (2 / 3 + 2 * s) - (5 / 3 + s) * z + 2 * t / (3 - c) * z ^ 2 := by
        rw [hzc, F_r0_identity t a (2 / 3 + 2 * s) (5 / 3 + s) c (3 - c) h3c.ne' rfl]
        exact div_nonneg (mul_nonneg hV.le hP) h3c.le
      apply chord_step (r0 := 0) hc0 h.le zero_lt_one hr0 hr1 (by linarith)
      · simpa using F0
      · linarith
    · -- the other end of the segment has `u = 1`
      have hcpos : 0 < c := by linarith
      have hzV : 2 / 3 + 2 * s ≤ z := by
        rw [hzc]; nlinarith [mul_nonneg (sub_nonneg.2 hc1.le) hV.le]
      have hB := boundary_u1 hts hst.le ht1 ht0 ha hQ hzV
      have hVz : (2 / 3 + 2 * s) / z = 1 / c := by rw [hzc]; field_simp
      rw [hVz] at hB
      have h2 : 3 - (1 - (1 - 1 / c)) * c = 2 := by field_simp; ring
      have hinv : 0 < 1 / c := by positivity
      apply chord_step (r0 := 1 - 1 / c) hc0 h.le (by linarith) _ hr1 (by linarith)
      · rw [h2]; exact hB
      · linarith
      · rw [sub_le_comm, le_div_iff₀ hcpos]; exact huc

/-! ## The term with `β` -/

/-- `r β / y² ≤ (1 + 4s/3) √r`, combined with the AM–GM step: with `y = (1 - r) / V`,
`(1 - s) r β_s(ψ_s'(r)) ≤ y² (5/21 + (3/2)(1 - s) r)`. -/
lemma beta_term_le {s r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (1 - s) * r * beta s (dpsi s r)
      ≤ ((1 - r) / (2 / 3 + 2 * s)) ^ 2 * (5 / 21 + 3 / 2 * (1 - s) * r) := by
  have hV : 0 < 2 / 3 + 2 * s := by linarith
  have hk := kap_pos
  have hw : 0 ≤ 1 - s := by linarith
  rcases hr1.eq_or_lt with rfl | hr
  · have h0 : dpsi s 1 = 0 := by rw [dpsi_of_le le_rfl]; simp
    rw [h0, beta_of_nonneg le_rfl]
    simp
  · obtain ⟨y, hy⟩ : ∃ y, y = (1 - r) / (2 / 3 + 2 * s) := ⟨_, rfl⟩
    have hy0 : 0 < y := by rw [hy]; exact div_pos (by linarith) hV
    have hg : dpsi s r = -2 * y := by rw [dpsi_of_le hr.le, hy]; field_simp; ring
    have hgneg : dpsi s r < 0 := by rw [hg]; linarith
    have hg2 : dpsi s r ^ 2 = 4 * y ^ 2 := by rw [hg]; ring
    have hrange := kap_mul_le hs0 hs1 hr.le
    rw [beta_of_neg hgneg, ← hy, hg2]
    obtain ⟨ρ, hρ0, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ r = ρ ^ 2 :=
      ⟨Real.sqrt r, Real.sqrt_pos.mpr hr0, (Real.sq_sqrt hr0.le).symm⟩
    obtain ⟨c, hc0, hc2, hcdef⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = kap ∧ c = Real.sqrt kap :=
      ⟨Real.sqrt kap, Real.sqrt_pos.mpr hk, Real.sq_sqrt hk.le, rfl⟩
    have hle : c * ρ ≤ Real.sqrt (kap + s * dpsi s r) := by
      have h1 : Real.sqrt (kap * r) = c * ρ := by
        rw [Real.sqrt_mul hk.le, hcdef, hρ2, Real.sqrt_sq hρ0.le]
      rw [← h1]
      exact Real.sqrt_le_sqrt hrange
    rw [← hcdef]
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = c + Real.sqrt (kap + s * dpsi s r) := ⟨_, rfl⟩
    rw [← hσ]
    have hσ1 : c * (1 + ρ) ≤ σ := by rw [hσ]; linarith
    have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ1
    have hσ2 : kap * (1 + ρ) ^ 2 ≤ σ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hσ1 2
      rw [mul_pow, hc2] at this
      exact this
    -- the scalar facts
    have h4ρ : 4 * ρ ≤ (1 + ρ) ^ 2 := by nlinarith [sq_nonneg (1 - ρ)]
    have hcub : (1 - s) * (1 + 4 * s / 3) ^ 2 ≤ 10 / 7 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + 4 / 3) (sq_nonneg (s - 5 / 12))]
    have hb : (1 - s) * (1 + 4 * s / 3) * ρ ≤ 5 / 21 + 3 / 2 * (1 - s) * ρ ^ 2 := by
      nlinarith [mul_nonneg hw (sq_nonneg (3 * ρ - (1 + 4 * s / 3)))]
    have hX0 : 0 ≤ 5 / 21 + 3 / 2 * (1 - s) * r := by positivity
    have hb' : (1 - s) * (kap + s) * ρ ≤ kap * (5 / 21 + 3 / 2 * (1 - s) * r) := by
      rw [hρ2]; unfold kap; linarith
    have hnn : 0 ≤ (1 - s) * (kap + s) * ρ := by positivity
    have h1 : (1 - s) * r * (kap + s) * 4 ≤ σ ^ 2 * (5 / 21 + 3 / 2 * (1 - s) * r) := by
      calc (1 - s) * r * (kap + s) * 4 = 4 * ρ * ((1 - s) * (kap + s) * ρ) := by rw [hρ2]; ring
        _ ≤ (1 + ρ) ^ 2 * ((1 - s) * (kap + s) * ρ) := mul_le_mul_of_nonneg_right h4ρ hnn
        _ ≤ (1 + ρ) ^ 2 * (kap * (5 / 21 + 3 / 2 * (1 - s) * r)) :=
            mul_le_mul_of_nonneg_left hb' (by positivity)
        _ = kap * (1 + ρ) ^ 2 * (5 / 21 + 3 / 2 * (1 - s) * r) := by ring
        _ ≤ σ ^ 2 * (5 / 21 + 3 / 2 * (1 - s) * r) := mul_le_mul_of_nonneg_right hσ2 hX0
    have e : (1 - s) * r * ((kap + s) * (4 * y ^ 2) / σ ^ 2)
        = y ^ 2 * ((1 - s) * r * (kap + s) * 4) / σ ^ 2 := by ring
    rw [e, div_le_iff₀ (pow_pos hσ0 2)]
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg y)
    linarith

/-! ## The lower side -/

/-- The right-hand side of (B.3) is nonnegative on the lower side: `0 < r ≤ 1`, `0 ≤ u ≤ 1`.
Here `ω = (r - 1) / V`, `D = W = V = 2/3 + 2s`, `U = 0`, `D₁ = 8/3`, `D_t = 2/3 + 2t`,
`b = 1/3`. -/
theorem lower_side {s t r u : ℝ} (hts : t / 2 ≤ s) (hst : s < t) (ht1 : t ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ ((r - 1) / (2 / 3 + 2 * s)) ^ 2
          * (8 / 3 * (2 / 3 + 2 * s) / (2 / 3 + 2 * t) + (1 - s) * r * (2 / 3 + 2 * s) / t)
        - s * (1 - s) * r / t * beta s (dpsi s r)
        + (r - 1) / (2 / 3 + 2 * s)
            * (2 / 3 + 2 * s + (1 - s) * (2 + (2 / 3 + 2 * s) * ((r - 1) / (2 / 3 + 2 * s)))) * u
        + (2 * t + r) / (3 - u) * u ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have hV : 0 < 2 / 3 + 2 * s := by linarith
  have hVt : 0 < 2 / 3 + 2 * t := by linarith
  have h3u : 0 < 3 - u := by linarith
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = 17 / (7 * (2 / 3 + 2 * t)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℝ, Q = (1 - s) * (2 / 3 + s / 2) / t := ⟨_, rfl⟩
  have ha : a * (14 + 42 * t) = 51 := by rw [ha_def]; field_simp; ring
  have hQ : Q * t = (1 - s) * (2 / 3 + s / 2) := by rw [hQ_def]; field_simp
  obtain ⟨y, hy⟩ : ∃ y, y = (1 - r) / (2 / 3 + 2 * s) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg (by linarith) hV.le
  have hyV : y * (2 / 3 + 2 * s) = 1 - r := by rw [hy]; field_simp
  have hω : (r - 1) / (2 / 3 + 2 * s) = -y := by rw [hy]; ring
  rw [hω]
  have hβ := beta_term_le hs0.le hs1.le hr0 hr1
  rw [← hy] at hβ
  generalize beta s (dpsi s r) = β at hβ ⊢
  -- the coefficient comparison
  have hC : 8 / 3 * (2 / 3 + 2 * s) / (2 / 3 + 2 * t) - a * (2 / 3 + 2 * s)
        + (1 - s) * r * (2 / 3 + 2 * s) / t - Q * r - s / t * (5 / 21 + 3 / 2 * (1 - s) * r)
      = 5 / 21 * ((2 / 3 + 2 * s) / (2 / 3 + 2 * t) - s / t) := by
    rw [ha_def, hQ_def]; field_simp; ring
  have hC' : 0 ≤ (2 / 3 + 2 * s) / (2 / 3 + 2 * t) - s / t := by
    rw [sub_nonneg, div_le_div_iff₀ ht0 hVt]; nlinarith
  have h2 : s / t * ((1 - s) * r * β) ≤ s / t * (y ^ 2 * (5 / 21 + 3 / 2 * (1 - s) * r)) :=
    mul_le_mul_of_nonneg_left hβ (by positivity)
  have hlin : 2 / 3 + 2 * s + (1 - s) * (2 + (2 / 3 + 2 * s) * -y) = 5 / 3 + s + (1 - s) * r := by
    linear_combination (-(1 - s)) * hyV
  rw [hlin]
  -- the remaining quantity is `y² F`
  have hG : 0 ≤ y ^ 2 * (a * (2 / 3 + 2 * s) + Q * r) - y * (5 / 3 + s + (1 - s) * r) * u
      + (2 * t + r) / (3 - u) * u ^ 2 := by
    rcases hy0.eq_or_lt with hy00 | hypos
    · rw [← hy00]
      have : 0 ≤ (2 * t + r) / (3 - u) * u ^ 2 :=
        mul_nonneg (div_nonneg (by linarith) h3u.le) (sq_nonneg u)
      simpa using this
    · have hF := F_nonneg hts hst ht1 ha hQ hr0.le hr1 (z := u / y) (div_nonneg hu0 hypos.le)
        (by
          rw [← hyV]
          have : y * (2 / 3 + 2 * s) * (u / y) = (2 / 3 + 2 * s) * u := by field_simp
          rw [this]
          nlinarith)
      have hzu : (1 - r) * (u / y / (2 / 3 + 2 * s)) = u := by
        rw [← hyV]; field_simp
      rw [hzu] at hF
      have e : y ^ 2 * (a * (2 / 3 + 2 * s) + Q * r) - y * (5 / 3 + s + (1 - s) * r) * u
            + (2 * t + r) / (3 - u) * u ^ 2
          = y ^ 2 * (a * (2 / 3 + 2 * s) + Q * r - (5 / 3 + s + (1 - s) * r) * (u / y)
              + (2 * t + r) / (3 - u) * (u / y) ^ 2) := by
        field_simp
      rw [e]
      exact mul_nonneg (sq_nonneg y) hF
  have h3 := mul_nonneg (sq_nonneg y) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 21) hC')
  rw [← hC] at h3
  have e1 : s * (1 - s) * r / t * β = s / t * ((1 - s) * r * β) := by ring
  rw [e1]
  nlinarith

end Scalar
end HiddenTarget
