import RandomOrderCert.Profile.Defs

/-!
# Tools for certified enclosures of the integrals of Appendix D

* `polyL cs x`: a polynomial given by its list of coefficients; `polyIntL cs 0` is its
  integral over `[0, 1]`.
* `integral_bounds`: if a continuous integrand on `[a, b]` lies between two such polynomials in
  the normalized variable `x = (s - a) / (b - a)`, then its integral lies between their
  integrals.
* `integral_congr_Ioo`: an integrand that agrees on the open interval with a function that is
  continuous on the closed interval is integrable, with the same integral.
* `expT`, `g_taylor`: the Taylor polynomial of `exp` with 13 terms and its error on `[-1, 0]`.
* `Encl f a b lo hi`: integrability of `f` on `[a, b]` together with `lo ≤ ∫_a^b f ≤ hi`, and
  `encl_of_poly`, which produces such an enclosure on one piece.
* The branches of the piecewise definitions `w`, `wI`, `pII`, `vII`.
-/

namespace Profile

open MeasureTheory Set

noncomputable section

/-! ## Polynomials given by coefficient lists -/

/-- Horner evaluation of the polynomial with coefficients `cs` (constant term first). -/
def polyL : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, y => c + y * polyL cs y

/-- `polyIntL cs j = ∫_0^1 y^j * polyL cs y dy`. -/
def polyIntL : List ℝ → ℕ → ℝ
  | [], _ => 0
  | c :: cs, j => c / ((j : ℝ) + 1) + polyIntL cs (j + 1)

lemma continuous_polyL (cs : List ℝ) : Continuous (polyL cs) := by
  induction cs with
  | nil => exact continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)

lemma integral_pow_mul_polyL (cs : List ℝ) (j : ℕ) :
    ∫ y in (0 : ℝ)..1, y ^ j * polyL cs y = polyIntL cs j := by
  induction cs generalizing j with
  | nil => simp [polyL, polyIntL]
  | cons c cs ih =>
    have h1 : ∀ y : ℝ, y ^ j * polyL (c :: cs) y = c * y ^ j + y ^ (j + 1) * polyL cs y := by
      intro y
      simp only [polyL]
      ring
    simp only [h1]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow, ih]
    · simp only [polyIntL]
      simp
      ring
    · exact (continuous_const.mul (continuous_pow j)).intervalIntegrable _ _
    · exact ((continuous_pow (j + 1)).mul (continuous_polyL cs)).intervalIntegrable _ _

lemma integral_polyL (cs : List ℝ) : ∫ y in (0 : ℝ)..1, polyL cs y = polyIntL cs 0 := by
  have := integral_pow_mul_polyL cs 0
  simpa using this

/-! ## Integrals -/

/-- Enclosure of an integral over `[a, b]` by polynomial bounds in the normalized variable. -/
lemma integral_bounds {fp : ℝ → ℝ} {a b : ℝ} (hab : a < b) (lo hi : List ℝ)
    (hc : ContinuousOn fp (Icc a b))
    (hlo : ∀ x, 0 ≤ x → x ≤ 1 → polyL lo x ≤ (b - a) * fp (a + (b - a) * x))
    (hhi : ∀ x, 0 ≤ x → x ≤ 1 → (b - a) * fp (a + (b - a) * x) ≤ polyL hi x) :
    polyIntL lo 0 ≤ ∫ s in a..b, fp s ∧ ∫ s in a..b, fp s ≤ polyIntL hi 0 := by
  have hba : b - a ≠ 0 := by linarith [sub_pos.2 hab]
  have e : ∫ s in a..b, fp s = ∫ x in (0 : ℝ)..1, (b - a) * fp (a + (b - a) * x) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_mul fp hba a]
    simp
    field_simp
  have hcomp : ContinuousOn (fun x => (b - a) * fp (a + (b - a) * x)) (Icc 0 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply hc.comp (by fun_prop)
    intro x hx
    constructor
    · nlinarith [hx.1, hx.2]
    · nlinarith [hx.1, hx.2]
  have hint : IntervalIntegrable (fun x => (b - a) * fp (a + (b - a) * x)) volume 0 1 :=
    hcomp.intervalIntegrable_of_Icc zero_le_one
  rw [e, ← integral_polyL lo, ← integral_polyL hi]
  constructor
  · apply intervalIntegral.integral_mono_on zero_le_one
      ((continuous_polyL lo).intervalIntegrable _ _) hint
    intro x hx
    exact hlo x hx.1 hx.2
  · apply intervalIntegral.integral_mono_on zero_le_one hint
      ((continuous_polyL hi).intervalIntegrable _ _)
    intro x hx
    exact hhi x hx.1 hx.2

/-- An integrand that agrees on `(a, b)` with a function that is continuous on `[a, b]`. -/
lemma integral_congr_Ioo {f fp : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (heq : ∀ s ∈ Ioo a b, f s = fp s) (hc : ContinuousOn fp (Icc a b)) :
    IntervalIntegrable f volume a b ∧ ∫ s in a..b, f s = ∫ s in a..b, fp s := by
  have hfp : IntervalIntegrable fp volume a b := hc.intervalIntegrable_of_Icc hab
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc a b → fp x = f x := by
    have hb : ({b}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) :=
      compl_mem_ae_iff.mpr (measure_singleton b)
    filter_upwards [hb] with x hx hmem
    rw [uIoc_of_le hab] at hmem
    have hxb : x ≠ b := hx
    exact (heq x ⟨hmem.1, lt_of_le_of_ne hmem.2 hxb⟩).symm
  constructor
  · exact hfp.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)
  · exact (intervalIntegral.integral_congr_ae hae).symm

/-! ## The exponential function -/

/-- The Taylor polynomial of `exp` with 13 terms. -/
def expT (y : ℝ) : ℝ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040
    + y ^ 8 / 40320 + y ^ 9 / 362880 + y ^ 10 / 3628800 + y ^ 11 / 39916800 + y ^ 12 / 479001600

/-- The error bound `(n + 1) / (n! n)` of `Real.exp_bound` for `n = 13`. -/
def rho : ℝ := 14 / (6227020800 * 13)

lemma rho_pos : 0 < rho := by unfold rho; norm_num

lemma exp_taylor {y : ℝ} (hy : |y| ≤ 1) : |Real.exp y - expT y| ≤ rho := by
  have h := Real.exp_bound hy (n := 13) (by norm_num)
  have h2 : |y| ^ 13 ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
  have e : ∑ m ∈ Finset.range 13, y ^ m / (m.factorial : ℝ) = expT y := by
    simp [Finset.sum_range_succ, Nat.factorial, expT]
  rw [e] at h
  refine le_trans h ?_
  have e2 : ((Nat.succ 13 : ℕ) : ℝ) / ((Nat.factorial 13 : ℕ) * (13 : ℕ)) = rho := by
    simp [Nat.factorial, rho]
  rw [e2]
  have := mul_le_mul_of_nonneg_right h2 rho_pos.le
  linarith

/-- `g(τ) = e^{τ - 1}` for `τ ∈ [0, 1]`. -/
lemma g_taylor {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : |g τ - expT (τ - 1)| ≤ rho := by
  apply exp_taylor
  rw [abs_le]
  constructor <;> linarith

lemma mul_le_of_abs_sub_le {A E T ρ Ab : ℝ} (hA : |A| ≤ Ab) (hE : |E - T| ≤ ρ) :
    A * E ≤ A * T + Ab * ρ := by
  have h1 : A * (E - T) ≤ |A| * |E - T| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |A| * |E - T| ≤ Ab * ρ :=
    mul_le_mul hA hE (abs_nonneg _) (le_trans (abs_nonneg _) hA)
  linarith

lemma mul_ge_of_abs_sub_le {A E T ρ Ab : ℝ} (hA : |A| ≤ Ab) (hE : |E - T| ≤ ρ) :
    A * T - Ab * ρ ≤ A * E := by
  have h1 : -(A * (E - T)) ≤ |A| * |E - T| := by
    rw [← abs_mul]; exact neg_le_abs _
  have h2 : |A| * |E - T| ≤ Ab * ρ :=
    mul_le_mul hA hE (abs_nonneg _) (le_trans (abs_nonneg _) hA)
  linarith

/-! ## Enclosures -/

/-- `Encl f a b lo hi`: the function `f` is integrable on `[a, b]` and
`lo ≤ ∫_a^b f ≤ hi`. -/
def Encl (f : ℝ → ℝ) (a b lo hi : ℝ) : Prop :=
  IntervalIntegrable f volume a b ∧ lo ≤ ∫ s in a..b, f s ∧ ∫ s in a..b, f s ≤ hi

lemma Encl.add {f : ℝ → ℝ} {a b c l₁ h₁ l₂ h₂ : ℝ} (H₁ : Encl f a b l₁ h₁)
    (H₂ : Encl f b c l₂ h₂) : Encl f a c (l₁ + l₂) (h₁ + h₂) := by
  have e := intervalIntegral.integral_add_adjacent_intervals H₁.1 H₂.1
  refine ⟨H₁.1.trans H₂.1, ?_, ?_⟩
  · rw [← e]; linarith [H₁.2.1, H₂.2.1]
  · rw [← e]; linarith [H₁.2.2, H₂.2.2]

lemma Encl.mono {f : ℝ → ℝ} {a b lo hi lo' hi' : ℝ} (H : Encl f a b lo hi)
    (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') : Encl f a b lo' hi' :=
  ⟨H.1, h₁.trans H.2.1, H.2.2.trans h₂⟩

/-- The enclosure of an integral over a piece `[a, b]` of length `sc`: the integrand `f` agrees
on the open piece with `fp`, which is continuous on the closed piece and lies between two
polynomials in the normalized variable. -/
lemma encl_of_poly {f fp : ℝ → ℝ} {a b sc : ℝ} (hab : a < b) (hsc : b - a = sc)
    (lo hi : List ℝ) (heq : ∀ s ∈ Ioo a b, f s = fp s) (hc : ContinuousOn fp (Icc a b))
    (hlo : ∀ x s, 0 ≤ x → x ≤ 1 → s = a + sc * x → polyL lo x ≤ sc * fp s)
    (hhi : ∀ x s, 0 ≤ x → x ≤ 1 → s = a + sc * x → sc * fp s ≤ polyL hi x) :
    Encl f a b (polyIntL lo 0) (polyIntL hi 0) := by
  subst hsc
  obtain ⟨hint, he⟩ := integral_congr_Ioo hab.le heq hc
  obtain ⟨h1, h2⟩ := integral_bounds hab lo hi hc (fun x hx0 hx1 => hlo x _ hx0 hx1 rfl)
    (fun x hx0 hx1 => hhi x _ hx0 hx1 rfl)
  exact ⟨hint, by rw [he]; exact h1, by rw [he]; exact h2⟩

lemma lo_of_mul {P π c dn F : ℝ} (hπ : 0 < π) (h : P * π ≤ c * dn * F) :
    P ≤ c * (F * (dn / π)) := by
  have e : c * (F * (dn / π)) = c * dn * F / π := by ring
  rw [e, le_div_iff₀ hπ]
  exact h

lemma hi_of_mul {P π c dn F : ℝ} (hπ : 0 < π) (h : c * dn * F ≤ P * π) :
    c * (F * (dn / π)) ≤ P := by
  have e : c * (F * (dn / π)) = c * dn * F / π := by ring
  rw [e, div_le_iff₀ hπ]
  exact h

/-- Continuity of an integrand of the form `F · (dn / π)` where `π > 0`. -/
lemma continuousOn_mul_div {F dn π : ℝ → ℝ} {S : Set ℝ} (hF : Continuous F)
    (hdn : Continuous dn) (hπ : Continuous π) (hpos : ∀ s ∈ S, 0 < π s) :
    ContinuousOn (fun s => F s * (dn s / π s)) S :=
  hF.continuousOn.mul (hdn.continuousOn.div hπ.continuousOn fun s hs => (hpos s hs).ne')

/-! ## The functions of a type -/

@[fun_prop]
lemma continuous_g {a : ℝ → ℝ} (ha : Continuous a) : Continuous fun x => g (a x) := by
  unfold g; fun_prop

@[fun_prop]
lemma continuous_nu {v s : ℝ → ℝ} (hv : Continuous v) (hs : Continuous s) :
    Continuous fun x => nu (v x) (s x) := by
  unfold nu; fun_prop

@[fun_prop]
lemma continuous_piW {u p v s : ℝ → ℝ} (hu : Continuous u) (hp : Continuous p)
    (hv : Continuous v) (hs : Continuous s) :
    Continuous fun x => piW (u x) (p x) (v x) (s x) := by
  unfold piW; fun_prop

@[fun_prop]
lemma continuous_piB {u p v s : ℝ → ℝ} (hu : Continuous u) (hp : Continuous p)
    (hv : Continuous v) (hs : Continuous s) :
    Continuous fun x => piB (u x) (p x) (v x) (s x) := by
  unfold piB; fun_prop

@[fun_prop]
lemma continuous_piA {u p v s : ℝ → ℝ} (hp : Continuous p)
    (hv : Continuous v) (hs : Continuous s) :
    Continuous fun x => piA (u x) (p x) (v x) (s x) := by
  unfold piA; fun_prop

@[fun_prop]
lemma continuous_G {u p v s : ℝ → ℝ} (hu : Continuous u) (hp : Continuous p)
    (hv : Continuous v) (hs : Continuous s) :
    Continuous fun x => G (u x) (p x) (v x) (s x) := by
  unfold G; fun_prop

lemma G_sub_piB (u p v s : ℝ) :
    G u p v s - piB u p v s
      = u * g u + (g p - g u) + (piA u p v s - piW u p v s) * g s
        - ((1 + nu v s) * g s - 2 * g v) := by
  unfold G; ring

/-! ## The piecewise definitions of the profile -/

lemma w_eq1 {s : ℝ} (h : s < 0.36) : w s = 0.4126 := by
  unfold w; rw [ite_eq_left h]

lemma w_eq2 {s : ℝ} (h1 : 0.36 ≤ s) (h2 : s < 0.5) : w s = 0.4126 - 0.345 * (s - 0.36) := by
  unfold w; rw [ite_eq_right (not_lt.mpr h1), ite_eq_left h2]

lemma w_eq3 {s : ℝ} (h1 : 0.5 ≤ s) (h2 : s < 0.67) : w s = 0.2961 - 0.198 * (s - 0.5) := by
  unfold w
  rw [ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr h1), ite_eq_left h2]

lemma w_eq4 {s : ℝ} (h1 : 0.67 ≤ s) (h2 : s < 0.705) :
    w s = 0.2594 - 1.314 * (s - 0.67) := by
  unfold w
  rw [ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr h1), ite_eq_left h2]

lemma w_eq5 {s : ℝ} (h1 : 0.705 ≤ s) : w s = 0.21 := by
  unfold w
  rw [ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr h1)]

lemma wI_in {s : ℝ} (h1 : 0.67 ≤ s) (h2 : s ≤ 0.76) : wI s = 0.7128 * (3.04 - 4 * s) := by
  unfold wI; rw [ite_eq_left ⟨h1, h2⟩]

lemma wI_lt {s : ℝ} (h : s < 0.67) : wI s = 0 := by
  unfold wI; rw [ite_eq_right (fun h' => absurd h'.1 (not_le.mpr h))]

lemma wI_gt {s : ℝ} (h : 0.76 < s) : wI s = 0 := by
  unfold wI; rw [ite_eq_right (fun h' => absurd h'.2 (not_le.mpr h))]

lemma pII_lt {s : ℝ} (h : s < 0.72) : pII s = 0 := by
  unfold pII; rw [ite_eq_left h]

lemma pII_ge {s : ℝ} (h : 0.72 ≤ s) : pII s = 1.6 * s - 0.66 := by
  unfold pII; rw [ite_eq_right (not_lt.mpr h)]

lemma vII_eq1 {s : ℝ} (h : s < 0.5) : vII s = s := by
  unfold vII; rw [ite_eq_left h]

lemma vII_eq2 {s : ℝ} (h1 : 0.5 ≤ s) (h2 : s < 0.72) : vII s = 0.5 := by
  unfold vII; rw [ite_eq_right (not_lt.mpr h1), ite_eq_left h2]

lemma vII_eq3 {s : ℝ} (h : 0.72 ≤ s) : vII s = s - 0.05 := by
  unfold vII; rw [ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr h)]

end

end Profile
