import OMAStatements.S_mo_261554
import Mathlib

/-
The answer to the question is negative: no function of the set `P` has the required properties.
The argument is ours (the page has no answer). It follows the lead of Kevin Buzzard's comment,
that every function of `P` extends to an entire function. The reply on the page, that the error
function is an entire sigmoid, does not close this lead, because the sigmoid of the question has
the special form `e^f - 1/2`: oddness means `e^{f(x)} + e^{f(-x)} = 1`, so the entire function
`e^F` (with `F` the extension of `f`) omits both `0` and `1`, and by Picard's little theorem it
is constant. Only oddness and the limit at `-∞` are used; boundedness, monotonicity and the
limit at `+∞` are not needed.

Mathlib does not contain Picard's little theorem, so the case needed here is proved from
scratch, by the classical route through a Bloch-type covering statement.

1. `exists_log`: a zero-free entire function `h` has an entire logarithm. The entire function
   `h'/h` has a primitive `Φ` on the whole plane (Morera for the plane, in Mathlib), the
   derivative of `h e^{-Φ}` vanishes, so `h = C e^{Φ}` with a constant `C ≠ 0`.

2. `ball_subset_range` (quantitative open mapping): let `F` be entire, `F'(p) ≠ 0`, and
   `‖F'‖ ≤ 2 ‖F'(p)‖` on the closed disc of radius `t` around `p`. By the Schwarz lemma applied
   to `F' - F'(p)` one gets `‖F'(z) - F'(p)‖ ≤ 4 ‖F'(p)‖ ‖z - p‖ / t` on the open disc. By the
   mean value inequality for `z ↦ F z - F'(p) (z - p)` on the closed disc of radius `t/8`, on the
   circle of radius `t/8` one has `‖F z - F p‖ ≥ ‖F'(p)‖ t/8 - ‖F'(p)‖ t/16 = ‖F'(p)‖ t/16`.
   Mathlib's lemma `DiffContOnCl.ball_subset_image_closedBall` (a consequence of the maximum
   principle) then shows that the range of `F` contains the disc of radius `‖F'(p)‖ t / 32`
   around `F p`.

3. `exists_ball_subset_range` (Bloch-type statement for entire functions): let `G` be entire with
   `G'(a₀) ≠ 0` and let `R > 0`. The continuous function `φ(z) = ‖G'(z)‖ (R - ‖z - a₀‖)` attains
   its maximum on the closed disc of radius `R` around `a₀` at a point `p`; `φ(p) ≥ φ(a₀) > 0`,
   so `p` is an interior point and `G'(p) ≠ 0`. With `t = (R - ‖p - a₀‖)/2`, maximality gives
   `‖G'‖ ≤ 2 ‖G'(p)‖` on the closed disc of radius `t` around `p`, and step 2 yields a disc of
   radius `‖G'(p)‖ t / 32 = φ(p)/64 ≥ R ‖G'(a₀)‖ / 64` inside the range of `G`. So the range of a
   non-constant entire function contains discs of every radius.

4. `exists_cosh_odd`: every closed disc of radius `6` contains a point `w` such that `cosh w` is
   an odd integer. Indeed for real `a`, `cosh` increases by at least `2` on `[|a|, |a| + 2]`
   (`cosh (b + 2) ≥ cosh b * cosh 2 ≥ 3 cosh b`), so by the intermediate value theorem it takes
   an odd integer value there; this gives a real `x` with `|x - a| ≤ 2` and `cosh x` an odd
   integer (`exists_real_cosh_odd`). For an integer `m`, `cosh (x + m π i) = (-1)^m cosh x` is
   again an odd integer, and `m` can be chosen with `|m π - Im c| ≤ π`.

5. `const_of_omits_odd` (the Picard-type statement): an entire function `k` that omits every odd
   integer is constant. Since `k ≠ ±1`, step 1 gives an entire `r` with `r^2 = k^2 - 1`. Then
   `(k + r)(k - r) = 1`, so `k + r` is zero-free and step 1 gives an entire `G` with
   `e^G = k + r`; then `e^{-G} = k - r` and `cosh G = k`. If `G` were not constant, its range
   would contain a disc of radius `7` (step 3), hence a point `w` with `cosh w` an odd integer
   (step 4), and `k` would take an odd integer value. So `G`, hence `k`, is constant.

6. `const_of_exp_add`: if `F` is entire and `e^{F(z)} + e^{F(-z)} = 1` for all complex `z`, then
   `F` is constant. Indeed `e^{F(z)} ≠ 1` for all `z` (otherwise `e^{F(-z)} = 0`), so `F`
   omits the integer multiples of `2 π i`, that is `k = F/(π i) - 1` omits the odd integers;
   apply step 5.

7. `exists_entire`: by induction on the definition of `P`, every `f` in `P` is the restriction to
   the real line of an entire function `F` (polynomials, `exp ∘ F`, products).

8. `OMA.disproof`: let `f` be as in `main`. Oddness of `e^f - 1/2` gives
   `e^{f(x)} + e^{f(-x)} = 1` for real `x`. The entire function `z ↦ e^{F(z)} + e^{F(-z)}` equals
   `1` on the real line, hence everywhere by the identity theorem (the real points accumulate at
   `0`). By step 6, `F` is constant, so `f` is constant, which contradicts `f(x) → -∞` as
   `x → -∞`.
-/

namespace OMA.P_mo_261554

open OMA.S_mo_261554
open Metric Set Filter Topology

/-- A zero-free entire function has an entire logarithm. -/
theorem exists_log (h : ℂ → ℂ) (hd : Differentiable ℂ h) (hne : ∀ z, h z ≠ 0) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ z, Complex.exp (L z) = h z := by
  have hq : Differentiable ℂ (fun z => deriv h z / h z) := hd.deriv.div hd hne
  obtain ⟨Φ, hΦ⟩ := hq.isExactOn_univ
  have hΦ' : ∀ z, HasDerivAt Φ (deriv h z / h z) z := fun z => hΦ z (mem_univ z)
  have hk : ∀ z, HasDerivAt (fun z => h z * Complex.exp (-Φ z)) 0 z := by
    intro z
    have h1 : HasDerivAt h (deriv h z) z := (hd z).hasDerivAt
    have h3 : HasDerivAt (fun z => Complex.exp (-Φ z))
        (Complex.exp (-Φ z) * (-(deriv h z / h z))) z := (hΦ' z).neg.cexp
    have h4 : HasDerivAt (fun z => h z * Complex.exp (-Φ z))
        (deriv h z * Complex.exp (-Φ z) + h z * (Complex.exp (-Φ z) * (-(deriv h z / h z)))) z :=
      h1.mul h3
    have h5 : h z * (deriv h z / h z) = deriv h z := by
      rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ (hne z)
    have h6 : deriv h z * Complex.exp (-Φ z) +
        h z * (Complex.exp (-Φ z) * (-(deriv h z / h z))) = 0 := by
      linear_combination (-Complex.exp (-Φ z)) * h5
    rw [h6] at h4
    exact h4
  have hconst : ∀ z, h z * Complex.exp (-Φ z) = h 0 * Complex.exp (-Φ 0) := fun z =>
    is_const_of_deriv_eq_zero (fun z => (hk z).differentiableAt) (fun z => (hk z).deriv) z 0
  have hC0 : h 0 * Complex.exp (-Φ 0) ≠ 0 := mul_ne_zero (hne 0) (Complex.exp_ne_zero _)
  refine ⟨fun z => Φ z + Complex.log (h 0 * Complex.exp (-Φ 0)), ?_, ?_⟩
  · exact fun z => ((hΦ' z).differentiableAt).add_const _
  · intro z
    rw [Complex.exp_add, Complex.exp_log hC0, ← hconst z, mul_comm (h z), ← mul_assoc,
      ← Complex.exp_add]
    simp

/-- Quantitative open mapping: if `‖F'‖ ≤ 2 ‖F'(p)‖` on the closed disc of radius `t` around `p`,
then the range of `F` contains the open disc of radius `‖F'(p)‖ t / 32` around `F p`. -/
theorem ball_subset_range (F : ℂ → ℂ) (hF : Differentiable ℂ F) (p : ℂ) (t : ℝ) (ht : 0 < t)
    (hp : deriv F p ≠ 0) (hb : ∀ z ∈ closedBall p t, ‖deriv F z‖ ≤ 2 * ‖deriv F p‖) :
    ball (F p) (‖deriv F p‖ * t / 32) ⊆ range F := by
  have ha0 : 0 < ‖deriv F p‖ := norm_pos_iff.2 hp
  have hD : Differentiable ℂ (fun z => deriv F z - deriv F p) := hF.deriv.sub_const _
  have hDb : ∀ z ∈ ball p t, ‖deriv F z - deriv F p‖ ≤ 4 * ‖deriv F p‖ / t * ‖z - p‖ := by
    intro z hz
    have hmaps : MapsTo (fun z => deriv F z - deriv F p) (ball p t)
        (closedBall ((fun z => deriv F z - deriv F p) p) (4 * ‖deriv F p‖)) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      have h1 := hb w (ball_subset_closedBall hw)
      have h2 : ‖deriv F w - deriv F p‖ ≤ ‖deriv F w‖ + ‖deriv F p‖ := norm_sub_le _ _
      simp only [sub_self, sub_zero]
      linarith
    have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hD.differentiableOn hmaps hz
    simpa [dist_eq_norm] using h3
  have hk : ∀ z, HasDerivAt (fun z => F z - deriv F p * (z - p)) (deriv F z - deriv F p) z := by
    intro z
    have h1 : HasDerivAt F (deriv F z) z := (hF z).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => deriv F p * (z - p)) (deriv F p) z := by
      simpa using ((hasDerivAt_id z).sub_const p).const_mul (deriv F p)
    exact h1.sub h2
  have hρ0 : 0 < t / 8 := by positivity
  have hsphere : ∀ z ∈ sphere p (t / 8), ‖deriv F p‖ * t / 16 ≤ ‖F z - F p‖ := by
    intro z hz
    have hzρ : ‖z - p‖ = t / 8 := by rwa [mem_sphere, dist_eq_norm] at hz
    have hkb : ‖(F z - deriv F p * (z - p)) - (F p - deriv F p * (p - p))‖
        ≤ (4 * ‖deriv F p‖ / t * (t / 8)) * ‖z - p‖ := by
      apply Convex.norm_image_sub_le_of_norm_deriv_le (s := closedBall p (t / 8))
        (f := fun z => F z - deriv F p * (z - p))
      · intro x _; exact (hk x).differentiableAt
      · intro x hx
        rw [(hk x).deriv]
        have hxn : ‖x - p‖ ≤ t / 8 := by rwa [mem_closedBall, dist_eq_norm] at hx
        have hx' : x ∈ ball p t := by
          rw [mem_ball, dist_eq_norm]; linarith
        calc ‖deriv F x - deriv F p‖ ≤ 4 * ‖deriv F p‖ / t * ‖x - p‖ := hDb x hx'
          _ ≤ 4 * ‖deriv F p‖ / t * (t / 8) := by gcongr
      · exact convex_closedBall p (t / 8)
      · exact mem_closedBall_self hρ0.le
      · exact sphere_subset_closedBall hz
    have heq : F z - F p = deriv F p * (z - p) +
        ((F z - deriv F p * (z - p)) - (F p - deriv F p * (p - p))) := by ring
    have h1 : ‖deriv F p * (z - p)‖ = ‖deriv F p‖ * (t / 8) := by rw [norm_mul, hzρ]
    have h2 : ‖deriv F p * (z - p)‖ -
        ‖(F z - deriv F p * (z - p)) - (F p - deriv F p * (p - p))‖ ≤ ‖F z - F p‖ := by
      have := norm_sub_norm_le (deriv F p * (z - p))
        (-((F z - deriv F p * (z - p)) - (F p - deriv F p * (p - p))))
      rw [norm_neg, sub_neg_eq_add] at this
      rw [heq]
      exact this
    have h3 : 4 * ‖deriv F p‖ / t * (t / 8) * (t / 8) = ‖deriv F p‖ * t / 16 := by
      field_simp; ring
    rw [hzρ, h3] at hkb
    rw [h1] at h2
    linarith
  have hfreq : ∃ᶠ z in 𝓝 p, F z ≠ F p := by
    have h1 : ∀ᶠ z in 𝓝[≠] p, F z ≠ F p := (hF p).hasDerivAt.eventually_ne hp
    exact h1.frequently.filter_mono nhdsWithin_le_nhds
  have hsub := DiffContOnCl.ball_subset_image_closedBall hF.diffContOnCl hρ0 hsphere hfreq
  intro w hw
  have hw' : w ∈ ball (F p) (‖deriv F p‖ * t / 16 / 2) := by
    rw [mem_ball] at hw ⊢; linarith
  obtain ⟨z, -, hz⟩ := hsub hw'
  exact ⟨z, hz⟩

/-- A Bloch-type statement for entire functions: if `G' (a₀) ≠ 0`, the range of `G` contains a
disc of radius `R ‖G' (a₀)‖ / 64`, for every `R > 0`. -/
theorem exists_ball_subset_range (G : ℂ → ℂ) (hG : Differentiable ℂ G) (a₀ : ℂ)
    (ha₀ : deriv G a₀ ≠ 0) (R : ℝ) (hR : 0 < R) :
    ∃ c : ℂ, ball c (R * ‖deriv G a₀‖ / 64) ⊆ range G := by
  have hφc : Continuous (fun z => ‖deriv G z‖ * (R - ‖z - a₀‖)) := by
    have : Continuous (deriv G) := hG.deriv.continuous
    fun_prop
  obtain ⟨p, hpmem, hpmax⟩ := (isCompact_closedBall a₀ R).exists_isMaxOn
    (nonempty_closedBall.2 hR.le) hφc.continuousOn
  have ha0 : 0 < ‖deriv G a₀‖ := norm_pos_iff.2 ha₀
  have hφp : ‖deriv G a₀‖ * R ≤ ‖deriv G p‖ * (R - ‖p - a₀‖) := by
    have := hpmax (mem_closedBall_self hR.le)
    simpa using this
  have hpos : 0 < ‖deriv G p‖ * (R - ‖p - a₀‖) := lt_of_lt_of_le (by positivity) hφp
  have hpR : ‖p - a₀‖ < R := by
    by_contra hcon
    rw [not_lt] at hcon
    have : ‖deriv G p‖ * (R - ‖p - a₀‖) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (by linarith)
    linarith
  have hdp : deriv G p ≠ 0 := by
    intro h0
    simp [h0] at hpos
  have ht0 : 0 < (R - ‖p - a₀‖) / 2 := by linarith
  have hb : ∀ z ∈ closedBall p ((R - ‖p - a₀‖) / 2), ‖deriv G z‖ ≤ 2 * ‖deriv G p‖ := by
    intro z hz
    have hzp : ‖z - p‖ ≤ (R - ‖p - a₀‖) / 2 := by rwa [mem_closedBall, dist_eq_norm] at hz
    have hza : ‖z - a₀‖ ≤ ‖z - p‖ + ‖p - a₀‖ := by
      have : z - a₀ = (z - p) + (p - a₀) := by ring
      rw [this]; exact norm_add_le _ _
    have hzmem : z ∈ closedBall a₀ R := by
      rw [mem_closedBall, dist_eq_norm]; linarith
    have h1 : ‖deriv G z‖ * (R - ‖z - a₀‖) ≤ ‖deriv G p‖ * (R - ‖p - a₀‖) := hpmax hzmem
    have h2 : ‖deriv G z‖ * ((R - ‖p - a₀‖) / 2) ≤ ‖deriv G z‖ * (R - ‖z - a₀‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      linarith
    have h4 : ‖deriv G z‖ * ((R - ‖p - a₀‖) / 2) ≤ (2 * ‖deriv G p‖) * ((R - ‖p - a₀‖) / 2) := by
      have : (2 * ‖deriv G p‖) * ((R - ‖p - a₀‖) / 2) = ‖deriv G p‖ * (R - ‖p - a₀‖) := by ring
      linarith
    exact le_of_mul_le_mul_right h4 ht0
  refine ⟨G p, ?_⟩
  have hsub := ball_subset_range G hG p _ ht0 hdp hb
  refine (ball_subset_ball ?_).trans hsub
  have : ‖deriv G p‖ * ((R - ‖p - a₀‖) / 2) / 32 = ‖deriv G p‖ * (R - ‖p - a₀‖) / 64 := by ring
  rw [this]
  linarith

theorem cosh_two_ge : (3 : ℝ) ≤ Real.cosh 2 := by
  rw [Real.cosh_eq]
  have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_gt_d9
  have h3 : 0 < Real.exp (-2) := Real.exp_pos _
  nlinarith

/-- Every real number is within distance `2` of a point where `cosh` is an odd integer. -/
theorem exists_real_cosh_odd (a : ℝ) :
    ∃ x : ℝ, |x - a| ≤ 2 ∧ ∃ j : ℤ, Real.cosh x = 2 * j + 1 := by
  have hb0 : 0 ≤ |a| := abs_nonneg a
  have hstep : Real.cosh |a| + 2 ≤ Real.cosh (|a| + 2) := by
    rw [Real.cosh_add]
    have h1 : 1 ≤ Real.cosh |a| := Real.one_le_cosh _
    have h2 : 0 ≤ Real.sinh |a| := Real.sinh_nonneg_iff.2 hb0
    have h3 : 0 ≤ Real.sinh 2 := Real.sinh_nonneg_iff.2 (by norm_num)
    have h4 := cosh_two_ge
    nlinarith [mul_nonneg h2 h3]
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℤ, Real.cosh |a| ≤ 2 * j + 1 ∧ (2 * j + 1 : ℝ) < Real.cosh |a| + 2 := by
    refine ⟨⌈(Real.cosh |a| - 1) / 2⌉, ?_, ?_⟩
    · have := Int.le_ceil ((Real.cosh |a| - 1) / 2)
      linarith
    · have := Int.ceil_lt_add_one ((Real.cosh |a| - 1) / 2)
      linarith
  have hivt : (2 * j + 1 : ℝ) ∈ Real.cosh '' Icc |a| (|a| + 2) := by
    apply intermediate_value_Icc (by linarith) Real.continuous_cosh.continuousOn
    exact ⟨hj1, by linarith⟩
  obtain ⟨x₀, ⟨hx1, hx2⟩, hx3⟩ := hivt
  rcases le_total 0 a with ha | ha
  · refine ⟨x₀, ?_, j, hx3⟩
    rw [abs_of_nonneg ha] at hx1 hx2
    rw [abs_le]; constructor <;> linarith
  · refine ⟨-x₀, ?_, j, by rw [Real.cosh_neg]; exact hx3⟩
    rw [abs_of_nonpos ha] at hx1 hx2
    rw [abs_le]; constructor <;> linarith

/-- Every closed disc of radius `6` contains a point where `cosh` is an odd integer. -/
theorem exists_cosh_odd (c : ℂ) :
    ∃ w ∈ closedBall c 6, ∃ n : ℤ, Complex.cosh w = 2 * n + 1 := by
  obtain ⟨x, hx, j, hj⟩ := exists_real_cosh_odd c.re
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm1 : (⌊c.im / Real.pi⌋ : ℝ) * Real.pi ≤ c.im := by
    have := Int.floor_le (c.im / Real.pi)
    calc (⌊c.im / Real.pi⌋ : ℝ) * Real.pi ≤ c.im / Real.pi * Real.pi := by gcongr
      _ = c.im := by field_simp
  have hm2 : c.im < ((⌊c.im / Real.pi⌋ : ℝ) + 1) * Real.pi := by
    have := Int.lt_floor_add_one (c.im / Real.pi)
    calc c.im = c.im / Real.pi * Real.pi := by field_simp
      _ < ((⌊c.im / Real.pi⌋ : ℝ) + 1) * Real.pi := by gcongr
  set m : ℤ := ⌊c.im / Real.pi⌋ with hm
  refine ⟨(x : ℂ) + ((m * Real.pi : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    have hre : ((x : ℂ) + ((m * Real.pi : ℝ) : ℂ) * Complex.I - c).re = x - c.re := by simp
    have him : ((x : ℂ) + ((m * Real.pi : ℝ) : ℂ) * Complex.I - c).im = m * Real.pi - c.im := by
      simp
    have h1 := Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + ((m * Real.pi : ℝ) : ℂ) * Complex.I - c)
    rw [hre, him] at h1
    have h2 : |(m : ℝ) * Real.pi - c.im| ≤ Real.pi := by
      rw [abs_le]; constructor <;> linarith
    have h3 := Real.pi_lt_d2
    linarith
  · rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.sin_int_mul_pi, Real.cos_int_mul_pi, ← Complex.ofReal_cosh, hj]
    rcases Int.even_or_odd m with hev | hodd
    · refine ⟨j, ?_⟩
      rw [hev.neg_one_zpow]; push_cast; ring
    · refine ⟨-j - 1, ?_⟩
      rw [hodd.neg_one_zpow]; push_cast; ring

/-- A Picard-type statement: an entire function that omits all odd integers is constant. -/
theorem const_of_omits_odd (k : ℂ → ℂ) (hk : Differentiable ℂ k)
    (homit : ∀ z, ∀ n : ℤ, k z ≠ 2 * n + 1) : ∀ z, k z = k 0 := by
  have h1 : ∀ z, k z ^ 2 - 1 ≠ 0 := by
    intro z h
    have : (k z - 1) * (k z + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact homit z 0 (by push_cast; linear_combination h')
    · exact homit z (-1) (by push_cast; linear_combination h')
  obtain ⟨L, hL, hLe⟩ := exists_log (fun z => k z ^ 2 - 1) (by fun_prop) h1
  have hr : Differentiable ℂ (fun z => Complex.exp (L z / 2)) := by fun_prop
  have hr2 : ∀ z, Complex.exp (L z / 2) ^ 2 = k z ^ 2 - 1 := by
    intro z
    rw [← hLe z, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  have h2 : ∀ z, k z + Complex.exp (L z / 2) ≠ 0 := by
    intro z h
    have : (k z + Complex.exp (L z / 2)) * (k z - Complex.exp (L z / 2)) = 1 := by
      linear_combination -(hr2 z)
    rw [h, zero_mul] at this
    exact zero_ne_one this
  obtain ⟨G, hG, hGe⟩ := exists_log (fun z => k z + Complex.exp (L z / 2)) (by fun_prop) h2
  have hcosh : ∀ z, Complex.cosh (G z) = k z := by
    intro z
    have hinv : Complex.exp (-G z) = k z - Complex.exp (L z / 2) := by
      rw [Complex.exp_neg, hGe z]
      exact inv_eq_of_mul_eq_one_right (by linear_combination -(hr2 z))
    rw [Complex.cosh, hGe z, hinv]
    ring
  have hGc : ∀ z, deriv G z = 0 := by
    by_contra hcon
    rw [not_forall] at hcon
    obtain ⟨a₀, ha₀⟩ := hcon
    have hn0 : 0 < ‖deriv G a₀‖ := norm_pos_iff.2 ha₀
    obtain ⟨c, hc⟩ := exists_ball_subset_range G hG a₀ ha₀ (64 * 7 / ‖deriv G a₀‖) (by positivity)
    have hrad : 64 * 7 / ‖deriv G a₀‖ * ‖deriv G a₀‖ / 64 = 7 := by field_simp
    rw [hrad] at hc
    obtain ⟨w, hw, n, hn⟩ := exists_cosh_odd c
    obtain ⟨z, hz⟩ := hc (closedBall_subset_ball (by norm_num) hw)
    exact homit z n (by rw [← hcosh z, hz, hn])
  intro z
  have : G z = G 0 := is_const_of_deriv_eq_zero hG hGc z 0
  rw [← hcosh z, ← hcosh 0, this]

/-- If `F` is entire and `e^{F(z)} + e^{F(-z)} = 1` for all `z`, then `F` is constant. -/
theorem const_of_exp_add (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (h : ∀ z, Complex.exp (F z) + Complex.exp (F (-z)) = 1) : ∀ z, F z = F 0 := by
  have hpi : (Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
  have hk := const_of_omits_odd (fun z => F z / (Real.pi * Complex.I) - 1) (by fun_prop) ?_
  · intro z
    have h1 : F z / (Real.pi * Complex.I) = F 0 / (Real.pi * Complex.I) := by
      linear_combination hk z
    exact (div_left_inj' hpi).1 h1
  · intro z n hn
    have hFz : F z = ((n + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have h1 : F z / (Real.pi * Complex.I) = 2 * n + 2 := by linear_combination hn
      rw [div_eq_iff hpi] at h1
      rw [h1]; push_cast; ring
    have h1 : Complex.exp (F z) = 1 := by
      rw [hFz]; exact Complex.exp_int_mul_two_pi_mul_I (n + 1)
    have h2 := h z
    rw [h1] at h2
    exact Complex.exp_ne_zero (F (-z)) (by linear_combination h2)

/-- Every function of the set `P` is the restriction of an entire function. -/
theorem exists_entire (f : ℝ → ℝ) (hf : InP f) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x : ℝ, F x = f x := by
  induction hf with
  | poly p =>
    refine ⟨fun z => Polynomial.aeval z p, Polynomial.differentiable_aeval p, ?_⟩
    intro x
    exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval x p
  | exp f _ ih =>
    obtain ⟨F, hF, hFx⟩ := ih
    exact ⟨fun z => Complex.exp (F z), hF.cexp, fun x => by simp [hFx]⟩
  | mul f g _ _ ihf ihg =>
    obtain ⟨F, hF, hFx⟩ := ihf
    obtain ⟨G, hG, hGx⟩ := ihg
    exact ⟨fun z => F z * G z, hF.mul hG, fun x => by simp [hFx, hGx]⟩

end OMA.P_mo_261554

open OMA.S_mo_261554 OMA.P_mo_261554 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261554.main) := by
  rintro ⟨f, hP, hbot, -, -, hodd, -⟩
  obtain ⟨F, hF, hFx⟩ := exists_entire f hP
  have hreal : ∀ x : ℝ, Real.exp (f x) + Real.exp (f (-x)) = 1 := by
    intro x
    have := hodd x
    simp only at this
    linarith
  have hΨ : Differentiable ℂ (fun z => Complex.exp (F z) + Complex.exp (F (-z))) := by
    have : Differentiable ℂ (fun z : ℂ => F (-z)) := hF.comp differentiable_neg
    exact hF.cexp.add this.cexp
  have hΨreal : ∀ x : ℝ, Complex.exp (F x) + Complex.exp (F (-(x : ℂ))) = 1 := by
    intro x
    rw [hFx, ← Complex.ofReal_neg, hFx, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      ← Complex.ofReal_add, hreal x, Complex.ofReal_one]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
      (fun z => Complex.exp (F z) + Complex.exp (F (-z))) z = (fun _ => (1 : ℂ)) z := by
    have htend : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    exact htend.frequently (Eventually.frequently (Eventually.of_forall hΨreal))
  have hΨ1 : (fun z => Complex.exp (F z) + Complex.exp (F (-z))) = fun _ => (1 : ℂ) :=
    AnalyticOnNhd.eq_of_frequently_eq (fun z _ => (hΨ.analyticAt z))
      (fun z _ => analyticAt_const) hfreq
  have hconst : ∀ z, F z = F 0 := const_of_exp_add F hF (fun z => congrFun hΨ1 z)
  have hfconst : ∀ x : ℝ, f x = f 0 := by
    intro x
    have h1 := hconst (x : ℂ)
    rw [hFx, ← Complex.ofReal_zero, hFx] at h1
    exact Complex.ofReal_injective h1
  obtain ⟨x, hx⟩ := (hbot.eventually (eventually_lt_atBot (f 0))).exists
  rw [hfconst x] at hx
  exact lt_irrefl _ hx
