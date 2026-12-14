import RandomOrderCert.HiddenTarget.Prob.Steps12
import RandomOrderCert.HiddenTarget.Scalar.Young

/-!
# Step 3: the potential for the deletion ratio of the target (Sections 5.4 and 5.5)

The experiment of Section 5.2 at level `k` (the target `T = j`, and a uniformly random
`k`-set `S ∋ j`) is the sum over `|S| = k`, `j ∈ S` of `Ej P j`, divided by `C(n-1, k-1)`.

* `Pot P v k` is the unnormalized potential `∑_{|S| = k} ∑_{j ∈ S} E[f(S) ψ_v(r_j(S)) 1{T = j}]`;
* `conv_sum` is the convexity step in the proof of Claim 5.2;
* `one_step` is Claim 5.2 combined with the decoupling by the Young-type inequality;
* `potential_chain` is the resulting inequality (5.11).
-/

set_option linter.unusedSectionVars false

open Finset

namespace HiddenTarget

open Scalar

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

section Defs

variable (P : (Fin n → α) → Fin n → ℝ)

/-- The unnormalized potential at level `k`, with the comparison function `ψ_v`. -/
noncomputable def Pot (v : ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ lev n k, ∑ j ∈ S, Ej P j (fun x => f P S x * psi v (rr P S j x))

/-- The right-hand side of the convexity step at level `k + 1`. -/
noncomputable def Xlev (v : ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ lev n (k + 1), ∑ j ∈ S, Ej P j (fun x =>
    chi v (rr P S j x) * (Yf P S x - f P S x + f P (S.erase j) x)
      + dpsi v (rr P S j x) * Yf P (S.erase j) x)

/-- `∑_{|S| = k+1} E[f(S) ∑_{j ∈ S} p_j C_k(r_j, L)]`. -/
noncomputable def TC (t s : ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ lev n (k + 1), Ew P (fun x => f P S x * ∑ j ∈ S,
    posterior P S x j * Ck t s (rr P S j x) (Lf P S x))

/-- `∑_{|S| = k} E[(1 - q(S)) f(S) α_v(L(S) / v)]`. -/
noncomputable def Talpha (v : ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ lev n k, Ew P (fun x => (1 - qS P S x) * (f P S x * alpha v (Lf P S x / v)))

lemma Pot_zero (v : ℝ) : Pot P v 0 = 0 := by simp [Pot, lev_zero]

end Defs

variable {P : (Fin n → α) → Fin n → ℝ}

/-- The convexity step: delete a further element `J ≠ j` from `S` and from `S \ j`, and use
the tangent planes of the perspective of `ψ_v`. -/
lemma conv_sum (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (k : ℕ) : (k : ℝ) * Pot P v (k + 1) - Xlev P v k ≤ ((n : ℝ) - k) * Pot P v k := by
  have hP : ∀ x j, 0 ≤ P x j := fun x j => (hpos x j).le
  have hDC : ∑ S ∈ lev n (k + 1), ∑ j ∈ S, ∑ J ∈ S.erase j,
        Ej P j (fun x => f P (S.erase J) x * psi v (rr P (S.erase J) j x))
      = ((n : ℝ) - k) * Pot P v k :=
    sum_lev_succ_erase_erase k (fun S j => Ej P j (fun x => f P S x * psi v (rr P S j x)))
  rw [← hDC, Pot, Xlev, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun S hS => ?_
  rw [mem_lev] at hS
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Ej_const_mul, ← Ej_sub, ← Ej_sum]
  refine Ej_mono hP j fun x => ?_
  have hcard : (S.erase j).card = k := by rw [card_erase_of_mem hj, hS]; rfl
  have hpt : ∀ J ∈ S.erase j,
      f P S x * psi v (rr P S j x) + chi v (rr P S j x) * (f P (S.erase J) x - f P S x)
        + dpsi v (rr P S j x) * (f P ((S.erase J).erase j) x - f P (S.erase j) x)
      ≤ f P (S.erase J) x * psi v (rr P (S.erase J) j x) := by
    intro J _
    exact psi_perspective hv0 hv1 (f_pos hpos hn S x) (f_pos hpos hn (S.erase J) x)
      (f P (S.erase j) x) (f P ((S.erase J).erase j) x)
  have hsum := Finset.sum_le_sum hpt
  have e1 : ∑ J ∈ S.erase j, (f P (S.erase J) x - f P S x)
      = -(Yf P S x - f P S x + f P (S.erase j) x) := by
    have h0 : (f P S x - f P (S.erase j) x) + ∑ J ∈ S.erase j, (f P S x - f P (S.erase J) x)
        = ∑ J ∈ S, (f P S x - f P (S.erase J) x) :=
      Finset.add_sum_erase S (fun J => f P S x - f P (S.erase J) x) hj
    have h' : ∑ J ∈ S.erase j, (f P (S.erase J) x - f P S x)
        = -∑ J ∈ S.erase j, (f P S x - f P (S.erase J) x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun J _ => by ring
    rw [h', Yf]
    linarith
  have e2 : ∑ J ∈ S.erase j, (f P ((S.erase J).erase j) x - f P (S.erase j) x)
      = -Yf P (S.erase j) x := by
    rw [Yf, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun J _ => by rw [Finset.erase_right_comm]; ring
  have e3 : ∑ J ∈ S.erase j, (f P S x * psi v (rr P S j x)
          + chi v (rr P S j x) * (f P (S.erase J) x - f P S x)
          + dpsi v (rr P S j x) * (f P ((S.erase J).erase j) x - f P (S.erase j) x))
      = (k : ℝ) * (f P S x * psi v (rr P S j x))
        + chi v (rr P S j x) * ∑ J ∈ S.erase j, (f P (S.erase J) x - f P S x)
        + dpsi v (rr P S j x)
            * ∑ J ∈ S.erase j, (f P ((S.erase J).erase j) x - f P (S.erase j) x) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [e3, e1, e2] at hsum
  linarith

/-- `Δ_k` collects the change of the parameter `v` of the comparison function from `s` to
`t = s + 1/n`. -/
lemma sum_Delta (hn : 2 ≤ n) (k : ℕ) {t s : ℝ} (hts : t - s = 1 / (n : ℝ)) :
    ∑ S ∈ lev n (k + 1), ∑ j ∈ S, Ej P j (fun x => f P S x * Delta t s (rr P S j x))
      = (n : ℝ) * (lam t * Pot P t (k + 1) - lam s * Pot P s (k + 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∀ S ∈ lev n (k + 1), ∀ j ∈ S,
      Ej P j (fun x => f P S x * Delta t s (rr P S j x))
        = (n : ℝ) * lam t * Ej P j (fun x => f P S x * psi t (rr P S j x))
          - (n : ℝ) * lam s * Ej P j (fun x => f P S x * psi s (rr P S j x)) := by
    intro S _ j _
    rw [← Ej_const_mul, ← Ej_const_mul, ← Ej_sub]
    refine Ej_congr P j fun x => ?_
    rw [Delta, hts]
    field_simp
  rw [Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun j hj => h1 S hS j hj]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Pot]
  ring

/-- The decoupling step: the Young-type inequality separates `ψ_s'(r)` from `Y(S \ j)`, and
the two translation rules (5.4), (5.5) express everything through what the observer sees. -/
lemma decouple (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (k : ℕ) (hk : k < n) {t s : ℝ}
    (hs : s = (k : ℝ) / n) :
    ∑ S ∈ lev n (k + 1), ∑ j ∈ S, Ej P j (fun x => f P S x * Delta t s (rr P S j x))
        + (1 - s) * Xlev P s k
      ≤ TC P t s k + s * (1 - s) * Talpha P s k := by
  have hP : ∀ x j, 0 ≤ P x j := fun x j => (hpos x j).le
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hkn : (k : ℝ) < n := by exact_mod_cast hk
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hn0]; exact hkn.le
  -- the pointwise inequality
  have hpt : ∀ S ∈ lev n (k + 1), ∀ j ∈ S, ∀ x,
      f P S x * Delta t s (rr P S j x)
        + (1 - s) * (chi s (rr P S j x) * (Yf P S x - f P S x + f P (S.erase j) x)
            + dpsi s (rr P S j x) * Yf P (S.erase j) x)
      ≤ f P S x * Ck t s (rr P S j x) (Lf P S x)
        + s * (1 - s) * (f P (S.erase j) x * alpha s (Lf P (S.erase j) x / s)) := by
    intro S hS j hj x
    rw [mem_lev] at hS
    have hcard : (S.erase j).card = k := by rw [card_erase_of_mem hj, hS]; rfl
    have hfL := f_mul_Lf hpos hn S x
    have hfr := f_mul_rr hpos hn S j x
    have hCk : f P S x * Ck t s (rr P S j x) (Lf P S x)
        = f P S x * Delta t s (rr P S j x)
          + (1 - s) * (chi s (rr P S j x) * (Yf P S x - f P S x + f P (S.erase j) x))
          + s * (1 - s) * (f P (S.erase j) x * beta s (dpsi s (rr P S j x))) := by
      rw [Ck]
      linear_combination ((1 - s) * chi s (rr P S j x)) * hfL
        + ((1 - s) * chi s (rr P S j x) + s * (1 - s) * beta s (dpsi s (rr P S j x))) * hfr
    have hyoung : (1 - s) * (dpsi s (rr P S j x) * Yf P (S.erase j) x)
        ≤ s * (1 - s) * (f P (S.erase j) x * beta s (dpsi s (rr P S j x)))
          + s * (1 - s) * (f P (S.erase j) x * alpha s (Lf P (S.erase j) x / s)) := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · -- level 1: `S \ j` is empty
        have hempty : S.erase j = ∅ := Finset.card_eq_zero.mp (by rw [hcard, hk0])
        have hs00 : s = 0 := by rw [hs, hk0]; simp
        rw [hempty, Yf_empty, hs00]
        simp
      · have hspos : 0 < s := by
          rw [hs]
          have : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
          positivity
        have hne : (S.erase j).Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hk0)
        have hfm := f_pos hpos hn (S.erase j) x
        have hL := Lf_le hpos hn hne x
        rw [hcard, ← hs] at hL
        have hu : Lf P (S.erase j) x / s ≤ 1 := (div_le_one hspos).mpr hL
        have hg := kap_add_mul_dpsi_nonneg hs0 hs1 (rr_pos hpos hn S j x).le
        have hy := young hs0 hu hg
        have hfY := f_mul_Lf hpos hn (S.erase j) x
        have hmul := mul_le_mul_of_nonneg_left hy
          (mul_nonneg (mul_nonneg hspos.le (sub_nonneg.mpr hs1)) hfm.le)
        have e : s * (1 - s) * f P (S.erase j) x
              * (dpsi s (rr P S j x) * (Lf P (S.erase j) x / s))
            = (1 - s) * (dpsi s (rr P S j x) * Yf P (S.erase j) x) := by
          rw [← hfY]
          field_simp
        rw [e] at hmul
        linarith
    rw [hCk]
    linarith
  -- sum the pointwise inequality
  have hL : ∑ S ∈ lev n (k + 1), ∑ j ∈ S, Ej P j (fun x => f P S x * Delta t s (rr P S j x))
        + (1 - s) * Xlev P s k
      = ∑ S ∈ lev n (k + 1), ∑ j ∈ S, Ej P j (fun x =>
          f P S x * Delta t s (rr P S j x)
            + (1 - s) * (chi s (rr P S j x) * (Yf P S x - f P S x + f P (S.erase j) x)
                + dpsi s (rr P S j x) * Yf P (S.erase j) x)) := by
    rw [Xlev, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Ej_const_mul, ← Ej_add]
  have hR1 : ∑ S ∈ lev n (k + 1), ∑ j ∈ S,
        Ej P j (fun x => f P S x * Ck t s (rr P S j x) (Lf P S x)) = TC P t s k := by
    rw [TC]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hm : ∀ j, Meas S (fun x => f P S x * Ck t s (rr P S j x) (Lf P S x)) := fun j =>
      (f_meas P S).mul ((rr_meas P S j).comp₂ (Ck t s) (Lf_meas P S))
    rw [Finset.sum_congr rfl fun j _ => (tower hpos hn (hm j) j).symm, ← Ew_sum]
    refine Ew_congr P fun x => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hR2 : ∑ S ∈ lev n (k + 1), ∑ j ∈ S,
        Ej P j (fun x => f P (S.erase j) x * alpha s (Lf P (S.erase j) x / s))
      = Talpha P s k := by
    have hDC : ∑ S ∈ lev n (k + 1), ∑ j ∈ S,
          Ej P j (fun x => f P (S.erase j) x * alpha s (Lf P (S.erase j) x / s))
        = ∑ S ∈ lev n k, ∑ j ∈ univ \ S, Ej P j (fun x => f P S x * alpha s (Lf P S x / s)) :=
      sum_lev_succ_erase k (fun S j => Ej P j (fun x => f P S x * alpha s (Lf P S x / s)))
    rw [hDC, Talpha]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hm : Meas S (fun x => f P S x * alpha s (Lf P S x / s)) :=
      (f_meas P S).mul ((Lf_meas P S).comp (fun L => alpha s (L / s)))
    exact sum_Ej_compl hpos hn hm
  rw [hL, ← hR1, ← hR2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S hS => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Ej_const_mul, ← Ej_add]
  exact Ej_mono hP j fun x => hpt S hS j hj x

/-- Claim 5.2 and the decoupling, at level `k + 1`: `s = k/n` and `t = (k+1)/n`. -/
lemma one_step (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) (k : ℕ) (hk : k < n) {t s : ℝ}
    (hs : s = (k : ℝ) / n) (ht : t = ((k : ℝ) + 1) / n) :
    (n : ℝ) * (lam t * gam n k * Pot P t (k + 1)) - (n : ℝ) * (lam s * gam n (k - 1) * Pot P s k)
      ≤ gam n k * TC P t s k + gam n k * (s * (1 - s)) * Talpha P s k := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hkn : (k : ℝ) < n := by exact_mod_cast hk
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hn0]; exact hkn.le
  have hks : (k : ℝ) = n * s := by rw [hs]; field_simp
  have hts : t - s = 1 / (n : ℝ) := by rw [hs, ht]; field_simp; ring
  have hγ : 0 ≤ gam n k := gam_nonneg n k
  have hconv := conv_sum hpos hn hs0 hs1 k
  have hTD := sum_Delta (P := P) hn k hts
  have hdec := decouple hpos hn k hk (t := t) hs
  have hd : gam n k * (1 - s) * ((n : ℝ) - n * s) * Pot P s k
      = (n : ℝ) * (s * (1 - s)) * gam n (k - 1) * Pot P s k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      rw [Pot_zero]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hg := gam_succ hk
      have hns : (n : ℝ) * s = (m : ℝ) + 1 := by rw [← hks]; push_cast; ring
      simp only [Nat.add_sub_cancel]
      linear_combination ((1 - s) * Pot P s (m + 1)) * hg
        - ((gam n (m + 1) + gam n m) * (1 - s) * Pot P s (m + 1)) * hns
  rw [hks] at hconv
  rw [hTD] at hdec
  simp only [lam] at hdec ⊢
  have h1 := mul_le_mul_of_nonneg_left hconv (mul_nonneg hγ (sub_nonneg.mpr hs1))
  have h2 := mul_le_mul_of_nonneg_left hdec hγ
  linarith [h1, h2, hd]

/-- The chain (5.11): the increments of the potential sum to zero. -/
theorem potential_chain (hpos : ∀ x j, 0 < P x j) (hn : 2 ≤ n) :
    0 ≤ ∑ k ∈ range n, gam n k *
      (TC P (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n) k
        + (((k + 1 : ℕ) : ℝ) / n) ^ 2 * Talpha P (((k + 1 : ℕ) : ℝ) / n) (k + 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- the potential
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ, ∀ k, Φ k
      = (n : ℝ) * (lam ((k : ℝ) / n) * gam n (k - 1) * Pot P ((k : ℝ) / n) k) := ⟨_, fun _ => rfl⟩
  have hΦ0 : Φ 0 = 0 := by rw [hΦ]; simp [lam]
  have hΦn : Φ n = 0 := by rw [hΦ, div_self hn0]; simp [lam]
  have hstep : ∀ k ∈ range n, Φ (k + 1) - Φ k
      ≤ gam n k * TC P (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n) k
        + gam n k * ((k : ℝ) / n * (1 - (k : ℝ) / n)) * Talpha P ((k : ℝ) / n) k := by
    intro k hk
    rw [mem_range] at hk
    have := one_step hpos hn k hk (s := (k : ℝ) / n) (t := ((k + 1 : ℕ) : ℝ) / n) rfl
      (by push_cast; ring)
    rw [hΦ, hΦ]
    exact this
  have htel : ∑ k ∈ range n, (Φ (k + 1) - Φ k) = 0 := by
    rw [Finset.sum_range_sub, hΦ0, hΦn, sub_zero]
  -- reindexing the terms with `α`
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, ∀ k, h k
      = gam n (k - 1) * ((k : ℝ) / n) ^ 2 * Talpha P ((k : ℝ) / n) k := ⟨_, fun _ => rfl⟩
  have hh0 : h 0 = 0 := by rw [hh]; simp
  have hhn : h n = 0 := by
    have : Talpha P ((n : ℝ) / n) n = 0 := by
      rw [Talpha, lev_self, Finset.sum_singleton]
      have : ∀ x, (1 - qS P univ x)
          * (f P univ x * alpha ((n : ℝ) / n) (Lf P univ x / ((n : ℝ) / n))) = 0 := fun x => by
        rw [qS_univ hpos hn x, sub_self, zero_mul]
      simp only [this, Ew, mul_zero, Finset.sum_const_zero]
    rw [hh, this, mul_zero]
  have hre : ∀ k ∈ range n,
      gam n k * ((k : ℝ) / n * (1 - (k : ℝ) / n)) * Talpha P ((k : ℝ) / n) k = h k := by
    intro k hk
    rw [mem_range] at hk
    rw [hh]
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      simp
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hg := gam_succ hk
      simp only [Nat.add_sub_cancel]
      have e : gam n (m + 1) * (1 - ((m + 1 : ℕ) : ℝ) / n) = gam n m * (((m + 1 : ℕ) : ℝ) / n) := by
        push_cast
        field_simp
        linarith
      linear_combination ((((m + 1 : ℕ) : ℝ) / n) * Talpha P (((m + 1 : ℕ) : ℝ) / n) (m + 1)) * e
  have hshift : ∑ k ∈ range n, h (k + 1) = ∑ k ∈ range n, h k := by
    have h1 := Finset.sum_range_succ h n
    have h2 := Finset.sum_range_succ' h n
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [htel, Finset.sum_add_distrib, Finset.sum_congr rfl hre, ← hshift] at hsum
  have hfinal : ∑ k ∈ range n, gam n k *
        (TC P (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n) k
          + (((k + 1 : ℕ) : ℝ) / n) ^ 2 * Talpha P (((k + 1 : ℕ) : ℝ) / n) (k + 1))
      = ∑ k ∈ range n, gam n k * TC P (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n) k
        + ∑ k ∈ range n, h (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hh]
    simp only [Nat.add_sub_cancel]
    ring
  rw [hfinal]
  exact hsum

end HiddenTarget
