import RandomOrderCert.HiddenTarget.Prob.Potential
import RandomOrderCert.HiddenTarget.Scalar.Main

/-!
# Step 4: the reduction to one object (Section 5.5)

`pointwise_core` is the inequality `(t - q) L ≥ B` of the paper, eq. (5.13), for one set `S`
and one value of its data: Jensen's inequality for `α_t`, Chebyshev's sum inequality for the
two nonincreasing functions `χ_s(r_j)` and `L_j = t - q r_j` of `r_j`, and the scalar
inequality `R_k(q, r_j) ≥ 0` (Lemma 5.4).
-/

set_option linter.unusedSectionVars false

open Finset

namespace HiddenTarget

open Scalar

/-- Chebyshev's sum inequality with weights: for similarly ordered `a` and `b`, the product of
the averages is at most the average of the products. -/
lemma chebyshev_weighted {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (hab : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (a i - a j) * (b i - b j)) :
    (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i) ≤ ∑ i ∈ s, w i * (a i * b i) := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((a i - a j) * (b i - b j)) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (hab i hi j hj)
  have h1 : (∑ i ∈ s, w i * (a i * b i)) * ∑ j ∈ s, w j
      = ∑ i ∈ s, ∑ j ∈ s, w i * (a i * b i) * w j := Finset.sum_mul_sum _ _ _ _
  have h2 : (∑ i ∈ s, w i * a i) * ∑ j ∈ s, w j * b j
      = ∑ i ∈ s, ∑ j ∈ s, w i * a i * (w j * b j) := Finset.sum_mul_sum _ _ _ _
  have h3 : (∑ i ∈ s, w i * b i) * ∑ j ∈ s, w j * a j
      = ∑ i ∈ s, ∑ j ∈ s, w i * b i * (w j * a j) := Finset.sum_mul_sum _ _ _ _
  have h4 : (∑ i ∈ s, w i) * ∑ j ∈ s, w j * (a j * b j)
      = ∑ i ∈ s, ∑ j ∈ s, w i * (w j * (a j * b j)) := Finset.sum_mul_sum _ _ _ _
  have e : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((a i - a j) * (b i - b j))
      = ∑ i ∈ s, ∑ j ∈ s, w i * (a i * b i) * w j - ∑ i ∈ s, ∑ j ∈ s, w i * a i * (w j * b j)
        - ∑ i ∈ s, ∑ j ∈ s, w i * b i * (w j * a j)
        + ∑ i ∈ s, ∑ j ∈ s, w i * (w j * (a j * b j)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, ← h1, ← h2, ← h3, ← h4, hw1] at h
  linarith

/-- The reduction to one object, eq. (5.13), for abstract posteriors `p j` and deletion
ratios `r j`. -/
lemma pointwise_core {ι : Type*} (S : Finset ι) (p r : ι → ℝ) {t s q L : ℝ}
    (ht0 : 0 < t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp : ∀ j ∈ S, 0 ≤ p j) (hpq : ∑ j ∈ S, p j = q) (hr : ∀ j ∈ S, 0 ≤ r j)
    (hL : L = t - ∑ j ∈ S, p j * r j) (hR : ∀ j ∈ S, 0 ≤ Rk t s q (r j)) :
    t ^ 2 * (1 - q) * alpha t (L / t) + ∑ j ∈ S, p j * Ck t s (r j) L ≤ (t - q) * L := by
  have hq' := hq0.ne'
  have ht' := ht0.ne'
  obtain ⟨w, hw⟩ : ∃ w : ι → ℝ, ∀ j, w j = p j / q := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, ∀ j, u j = 1 - q * r j / t := ⟨_, fun _ => rfl⟩
  have hw0 : ∀ j ∈ S, 0 ≤ w j := fun j hj => by
    rw [hw]; exact div_nonneg (hp j hj) hq0.le
  have hw1 : ∑ j ∈ S, w j = 1 := by
    simp only [hw]
    rw [← Finset.sum_div, hpq, div_self hq']
  have hpw : ∀ j, p j = q * w j := fun j => by rw [hw]; field_simp
  have hu1 : ∀ j ∈ S, u j ≤ 1 := fun j hj => by
    rw [hu]
    have : 0 ≤ q * r j / t := div_nonneg (mul_nonneg hq0.le (hr j hj)) ht0.le
    linarith
  -- `L` is the average of the `L_j = t u_j`
  have hLsum : L = ∑ j ∈ S, w j * (t * u j) := by
    have : ∀ j ∈ S, w j * (t * u j) = t / q * p j - p j * r j := fun j _ => by
      rw [hw, hu]
      field_simp
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, hpq, hL]
    field_simp
  have hLt : L / t = ∑ j ∈ S, w j * u j := by
    rw [hLsum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  -- Jensen's inequality
  have hJ : alpha t (L / t) ≤ ∑ j ∈ S, w j * alpha t (u j) := by
    rw [hLt]
    exact alpha_jensen ht0.le S w u hw0 hw1 hu1
  -- Chebyshev's sum inequality
  have hC : (∑ j ∈ S, w j * chi s (r j)) * (∑ j ∈ S, w j * (t * u j))
      ≤ ∑ j ∈ S, w j * (chi s (r j) * (t * u j)) := by
    refine chebyshev_weighted S w (fun j => chi s (r j)) (fun j => t * u j) hw0 hw1 ?_
    intro i hi j hj
    have e : t * u i - t * u j = q * (r j - r i) := by
      rw [hu, hu]
      field_simp
      ring
    show 0 ≤ (chi s (r i) - chi s (r j)) * (t * u i - t * u j)
    rw [e]
    rcases le_total (r i) (r j) with h | h
    · have := chi_antitone hs0 hs1 (hr i hi) h
      exact mul_nonneg (by linarith) (mul_nonneg hq0.le (by linarith))
    · have := chi_antitone hs0 hs1 (hr j hj) h
      have e' : (chi s (r i) - chi s (r j)) * (q * (r j - r i))
          = (chi s (r j) - chi s (r i)) * (q * (r i - r j)) := by ring
      rw [e']
      exact mul_nonneg (by linarith) (mul_nonneg hq0.le (by linarith))
  -- the scalar inequality, averaged
  have hRsum : 0 ≤ ∑ j ∈ S, w j * Rk t s q (r j) :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hw0 j hj) (hR j hj)
  have hRexp : ∑ j ∈ S, w j * Rk t s q (r j)
      = (t - q) * L - t ^ 2 * (1 - q) * ∑ j ∈ S, w j * alpha t (u j)
        - ∑ j ∈ S, p j * Ck t s (r j) (t * u j) := by
    have : ∀ j ∈ S, w j * Rk t s q (r j)
        = (t - q) * (w j * (t * u j)) - t ^ 2 * (1 - q) * (w j * alpha t (u j))
          - p j * Ck t s (r j) (t * u j) := fun j _ => by
      rw [Rk, ← hu j, hpw j]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← hLsum]
  -- replacing `L` by `L_j` in the terms of object `j`
  have hA : ∑ j ∈ S, p j * Ck t s (r j) L ≤ ∑ j ∈ S, p j * Ck t s (r j) (t * u j) := by
    have hterm : ∀ j ∈ S, p j * Ck t s (r j) (t * u j) - p j * Ck t s (r j) L
        = (1 - s) * q * (w j * (chi s (r j) * (t * u j)))
          - (1 - s) * q * L * (w j * chi s (r j)) := fun j _ => by
      rw [Ck, Ck, hpw j]
      ring
    have hdiff : ∑ j ∈ S, p j * Ck t s (r j) (t * u j) - ∑ j ∈ S, p j * Ck t s (r j) L
        = (1 - s) * q * ∑ j ∈ S, w j * (chi s (r j) * (t * u j))
          - (1 - s) * q * L * ∑ j ∈ S, w j * chi s (r j) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [← hLsum] at hC
    have h3 := mul_le_mul_of_nonneg_left hC (mul_nonneg (sub_nonneg.mpr hs1) hq0.le)
    linarith
  have hB : t ^ 2 * (1 - q) * alpha t (L / t)
      ≤ t ^ 2 * (1 - q) * ∑ j ∈ S, w j * alpha t (u j) :=
    mul_le_mul_of_nonneg_left hJ (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hq1))
  linarith

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {P : (Fin n → α) → Fin n → ℝ}

/-- Eq. (5.13) and Lemma 5.4 at level `k + 1`: `f · B ≤ (t - q) Y` for every `(k+1)`-set `S`
and every value of the data. -/
lemma pointwise_level (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (k : ℕ) (hk : k < n)
    {S : Finset (Fin n)} (hS : S ∈ lev n (k + 1)) (x : Fin n → α) :
    f P S x * ((((k + 1 : ℕ) : ℝ) / n) ^ 2 * (1 - qS P S x)
          * alpha (((k + 1 : ℕ) : ℝ) / n) (Lf P S x / (((k + 1 : ℕ) : ℝ) / n))
        + ∑ j ∈ S, posterior P S x j
            * Ck (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n) (rr P S j x) (Lf P S x))
      ≤ (((k + 1 : ℕ) : ℝ) / n - qS P S x) * Yf P S x := by
  rw [mem_lev] at hS
  have hne : S.Nonempty := card_pos.mp (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((k + 1 : ℕ) : ℝ) / n := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (k : ℝ) / n := ⟨_, rfl⟩
  have ht' : t = ((k : ℝ) + 1) / n := by rw [ht]; push_cast; ring
  rw [← ht, ← hs]
  have ht0 : 0 < t := by rw [ht']; positivity
  have ht1 : t ≤ 1 := by rw [ht', div_le_one hn0]; exact hkn
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hst : s < t := by
    rw [hs, ht', div_lt_div_iff_of_pos_right hn0]
    linarith
  have hs1 : s ≤ 1 := by linarith
  have hq0 := qS_pos hpos hn hne x
  have hq1 := qS_le_one hpos hn S x
  have hf := f_pos hpos hn S x
  have hL : Lf P S x = t - ∑ j ∈ S, posterior P S x j * rr P S j x := by
    rw [Lf_eq hpos hn hne x, hS, ht]
  have hR : ∀ j ∈ S, 0 ≤ Rk t s (qS P S x) (rr P S j x) := by
    intro j hj
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · -- level 1
      subst hk0
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
      obtain rfl : j = a := Finset.mem_singleton.mp hj
      have hs00 : s = 0 := by rw [hs]; simp
      have ht1n : t = 1 / (n : ℝ) := by rw [ht']; simp
      have hq : qS P {j} x = posterior P {j} x j := by simp [qS]
      rw [hs00, hq]
      refine Rk_one ht0 ?_ (posterior_pos hpos hn {j} x j) (posterior_lt_one hpos hn {j} x j) ?_
      · rw [ht1n, div_le_div_iff₀ hn0 (by norm_num)]
        linarith
      · rw [rr_singleton hpos hn j x, rho, ht1n]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      refine Rk_nonneg ?_ hst ht1 hq0 hq1 (rr_pos hpos hn S j x)
      rw [hs, ht', div_div, div_le_div_iff₀ (by positivity) hn0]
      nlinarith
  have hcore := pointwise_core S (fun j => posterior P S x j) (fun j => rr P S j x) ht0 hs0 hs1
    hq0 hq1 (fun j _ => (posterior_pos hpos hn S x j).le) rfl
    (fun j _ => (rr_pos hpos hn S j x).le) hL hR
  have hmul := mul_le_mul_of_nonneg_left hcore hf.le
  have hfL := f_mul_Lf hpos hn S x
  calc f P S x * (t ^ 2 * (1 - qS P S x) * alpha t (Lf P S x / t)
          + ∑ j ∈ S, posterior P S x j * Ck t s (rr P S j x) (Lf P S x))
      ≤ f P S x * ((t - qS P S x) * Lf P S x) := hmul
    _ = (t - qS P S x) * Yf P S x := by rw [← hfL]; ring

end HiddenTarget
