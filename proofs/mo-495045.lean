import OMAStatements.S_mo_495045
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OMA.P_mo_495045

open OMA.S_mo_495045 MeasureTheory Filter Topology Set

/-! ### Part 1: Fundamental theorem of calculus for `∫₀ˣ g(t)/t dt` -/

private lemma hasDerivAt_integral_div {g : ℝ → ℝ} {s : Set ℝ} {c : ℝ}
    (hs : IsOpen s) (hg_cont : ContinuousOn g s) (hg0 : g 0 = 0)
    (hg_deriv0 : HasDerivAt g c 0) {x : ℝ} (hx : x ∈ s) (hsub : Set.uIcc 0 x ⊆ s) :
    HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, g t / t) (if x = 0 then c else g x / x) x := by
  let f : ℝ → ℝ := fun t => if t = 0 then c else g t / t
  have hf_cont : ∀ y ∈ s, ContinuousAt f y := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      have h1 : Tendsto (slope g 0) (𝓝[≠] 0) (𝓝 c) :=
        hasDerivAt_iff_tendsto_slope.mp hg_deriv0
      have h2 : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := by
        have hfeq : f =ᶠ[𝓝[≠] 0] slope g 0 := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
          simp [f, slope_def_field, ht, hg0]
        simpa [f] using h1.congr' hfeq.symm
      rw [← continuousWithinAt_compl_self]
      exact h2
    · have hfeq : f =ᶠ[𝓝 y] fun t => g t / t := by
        filter_upwards [isOpen_ne.mem_nhds hy0] with t ht
        simp [f, ht]
      exact ((hg_cont.continuousAt (hs.mem_nhds hy)).div continuousAt_id hy0).congr hfeq.symm
  have hint_eq : (fun u => ∫ t in (0 : ℝ)..u, g t / t) = (fun u => ∫ t in (0 : ℝ)..u, f t) := by
    ext u
    apply intervalIntegral.integral_congr_ae
    have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with t ht _
    simp [f, ht]
  rw [hint_eq]
  have hf_on : ContinuousOn f s := fun y hy => (hf_cont y hy).continuousWithinAt
  have hf_int : IntervalIntegrable f volume 0 x := (hf_on.mono hsub).intervalIntegrable
  have hf_meas : StronglyMeasurableAtFilter f (𝓝 x) :=
    hf_on.stronglyMeasurableAtFilter hs x hx
  exact intervalIntegral.integral_hasDerivAt_right hf_int hf_meas (hf_cont x hx)

/-! ### Part 2: Derivatives of `dilogReal`, `dilogRePi6`, `dilogRe2Pi3`, and `dilogReUnit` -/

private lemma hasDerivAt_quad (a b c x : ℝ) :
    HasDerivAt (fun t : ℝ => a + b * t + c * t ^ 2) (b + 2 * c * x) x := by
  have h1 : HasDerivAt (fun t : ℝ => a + b * t) (0 + b * 1) x :=
    (hasDerivAt_const x a).fun_add ((hasDerivAt_id x).const_mul b)
  have h2 : HasDerivAt (fun t : ℝ => c * t ^ 2) (c * (2 * x ^ 1)) x :=
    (hasDerivAt_pow 2 x).const_mul c
  exact (h1.fun_add h2).congr_deriv (by ring)

private lemma hasDerivAt_dilogReal {x : ℝ} (hx : x < 1) :
    HasDerivAt dilogReal (if x = 0 then 1 else -Real.log (1 - x) / x) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1) 0 := by
    have hd : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
    exact (hd.log (by norm_num)).congr_deriv (by norm_num)
  have hcont : ContinuousOn (fun t : ℝ => Real.log (1 - t)) (Set.Iio 1) := by
    intro t ht
    have hc : ContinuousAt (fun t : ℝ => 1 - t) t := by fun_prop
    have hne : 1 - t ≠ 0 := by linarith [show t < 1 from ht]
    exact (hc.log hne).continuousWithinAt
  have hsub : Set.uIcc 0 x ⊆ Set.Iio 1 := by
    intro t ht
    show t < 1
    rcases Set.mem_uIcc.mp ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  have hint := hasDerivAt_integral_div isOpen_Iio hcont (by simp) h1 hx hsub
  exact hint.fun_neg.congr_deriv (by split_ifs <;> ring)

private lemma quadPi6_pos (t : ℝ) : 0 < 1 - Real.sqrt 3 * t + t ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (t - Real.sqrt 3 / 2)]

private lemma hasDerivAt_dilogRePi6 (r : ℝ) :
    HasDerivAt dilogRePi6
      (if r = 0 then Real.sqrt 3 / 2 else -(1 / 2) * (Real.log (1 - Real.sqrt 3 * r + r ^ 2) / r)) r := by
  have h1 : HasDerivAt (fun t : ℝ => Real.log (1 - Real.sqrt 3 * t + t ^ 2)) (-Real.sqrt 3) 0 := by
    have hd : HasDerivAt (fun t : ℝ => 1 - Real.sqrt 3 * t + t ^ 2) (-Real.sqrt 3) 0 := by
      have hq := hasDerivAt_quad 1 (-Real.sqrt 3) 1 0
      have heq : (fun t : ℝ => 1 + -Real.sqrt 3 * t + 1 * t ^ 2) =
          (fun t : ℝ => 1 - Real.sqrt 3 * t + t ^ 2) := by ext t; ring
      rw [heq] at hq
      exact hq.congr_deriv (by ring)
    exact (hd.log (by norm_num)).congr_deriv (by norm_num)
  have hcont : ContinuousOn (fun t : ℝ => Real.log (1 - Real.sqrt 3 * t + t ^ 2)) Set.univ := by
    intro t _
    have hc : ContinuousAt (fun t : ℝ => 1 - Real.sqrt 3 * t + t ^ 2) t := by fun_prop
    exact (hc.log (ne_of_gt (quadPi6_pos t))).continuousWithinAt
  have hint := hasDerivAt_integral_div isOpen_univ hcont (by simp) h1 (Set.mem_univ r) (Set.subset_univ _)
  exact (hint.const_mul (-(1 / 2 : ℝ))).congr_deriv (by split_ifs <;> ring)

private lemma quad2Pi3_pos (t : ℝ) : 0 < 1 + t + t ^ 2 := by
  nlinarith [sq_nonneg (t + 1 / 2)]

private lemma hasDerivAt_dilogRe2Pi3 (r : ℝ) :
    HasDerivAt dilogRe2Pi3
      (if r = 0 then -(1 / 2) else -(1 / 2) * (Real.log (1 + r + r ^ 2) / r)) r := by
  have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t + t ^ 2)) 1 0 := by
    have hd : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2) 1 0 := by
      have hq := hasDerivAt_quad 1 1 1 0
      have heq : (fun t : ℝ => 1 + 1 * t + 1 * t ^ 2) = (fun t : ℝ => 1 + t + t ^ 2) := by
        ext t; ring
      rw [heq] at hq
      exact hq.congr_deriv (by ring)
    exact (hd.log (by norm_num)).congr_deriv (by norm_num)
  have hcont : ContinuousOn (fun t : ℝ => Real.log (1 + t + t ^ 2)) Set.univ := by
    intro t _
    have hc : ContinuousAt (fun t : ℝ => 1 + t + t ^ 2) t := by fun_prop
    exact (hc.log (ne_of_gt (quad2Pi3_pos t))).continuousWithinAt
  have hint := hasDerivAt_integral_div isOpen_univ hcont (by simp) h1 (Set.mem_univ r) (Set.subset_univ _)
  exact (hint.const_mul (-(1 / 2 : ℝ))).congr_deriv (by split_ifs <;> ring)

/-! ### Part 3: Full-domain Lewin identity (`r < √3`) and cubic identity (`r < 1`) -/

private lemma lewin_integral (r : ℝ) (hr : r < Real.sqrt 3) :
    -dilogRePi6 r
      + (1 / 12) * dilogReal (-((r / (Real.sqrt 3 - r)) ^ 3))
      - (3 / 4) * dilogReal (-r / (Real.sqrt 3 - r))
      + (1 / 4) * dilogReal (r * (Real.sqrt 3 - r)) = 0 := by
  set s : ℝ := Real.sqrt 3
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let F : ℝ → ℝ := fun x =>
    -dilogRePi6 x
      + (1 / 12) * dilogReal (-((x / (s - x)) ^ 3))
      - (3 / 4) * dilogReal (-x / (s - x))
      + (1 / 4) * dilogReal (x * (s - x))
  have hF0 : F 0 = 0 := by
    simp [F, dilogRePi6, dilogReal]
  have hderiv : ∀ x ∈ Set.Iio s, HasDerivAt F 0 x := by
    intro x hx
    have hdx_pos : 0 < s - x := sub_pos.mpr hx
    have hdx_ne : s - x ≠ 0 := ne_of_gt hdx_pos
    have hQ_pos : 0 < 1 - s * x + x ^ 2 := quadPi6_pos x
    have hden : HasDerivAt (fun t => s - t) (-1) x :=
      ((hasDerivAt_const x s).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hu : HasDerivAt (fun t => t / (s - t)) (s / (s - x) ^ 2) x :=
      ((hasDerivAt_id x).fun_div hden hdx_ne).congr_deriv (by
        dsimp only [id]
        field_simp [hdx_ne]
        ring)
    have ha2 : HasDerivAt (fun t => -((t / (s - t)) ^ 3))
        (-(3 * (x / (s - x)) ^ 2 * (s / (s - x) ^ 2))) x :=
      (hu.pow 3).fun_neg.congr_deriv (by ring)
    have ha2_lt : -((x / (s - x)) ^ 3) < 1 := by
      have h1 : 0 < 1 + (x / (s - x)) ^ 3 := by
        have hident : 1 + (x / (s - x)) ^ 3 = 3 * s * (1 - s * x + x ^ 2) / (s - x) ^ 3 := by
          field_simp [hdx_ne]
          nlinarith [hs_sq]
        rw [hident]
        positivity
      linarith
    have ha3 : HasDerivAt (fun t => -t / (s - t)) (-(s / (s - x) ^ 2)) x := by
      have h := hu.fun_neg
      have heq : (fun t : ℝ => -(t / (s - t))) = (fun t : ℝ => -t / (s - t)) := by
        ext t; ring
      rwa [heq] at h
    have ha3_lt : -x / (s - x) < 1 := by
      have h1 : 0 < 1 - (-x / (s - x)) := by
        have hident : 1 - (-x / (s - x)) = s / (s - x) := by
          field_simp [hdx_ne]
          ring
        rw [hident]
        positivity
      linarith
    have ha4 : HasDerivAt (fun t => t * (s - t)) (s - 2 * x) x :=
      ((hasDerivAt_id x).fun_mul hden).congr_deriv (by dsimp only [id]; ring)
    have ha4_lt : x * (s - x) < 1 := by linarith
    have ht1 : HasDerivAt (fun t => -dilogRePi6 t)
        (-(if x = 0 then s / 2 else -(1 / 2) * (Real.log (1 - s * x + x ^ 2) / x))) x :=
      (hasDerivAt_dilogRePi6 x).fun_neg
    have ht2 : HasDerivAt (fun t => (1 / 12) * dilogReal (-((t / (s - t)) ^ 3)))
        ((1 / 12) * ((if -((x / (s - x)) ^ 3) = 0 then 1
          else -Real.log (1 - -((x / (s - x)) ^ 3)) / -((x / (s - x)) ^ 3)) *
          (-(3 * (x / (s - x)) ^ 2 * (s / (s - x) ^ 2))))) x :=
      (HasDerivAt.comp (h := fun t => -((t / (s - t)) ^ 3)) x
        (hasDerivAt_dilogReal ha2_lt) ha2).const_mul (1 / 12)
    have ht3 : HasDerivAt (fun t => (3 / 4) * dilogReal (-t / (s - t)))
        ((3 / 4) * ((if -x / (s - x) = 0 then 1
          else -Real.log (1 - -x / (s - x)) / (-x / (s - x))) *
          (-(s / (s - x) ^ 2)))) x :=
      (HasDerivAt.comp (h := fun t => -t / (s - t)) x
        (hasDerivAt_dilogReal ha3_lt) ha3).const_mul (3 / 4)
    have ht4 : HasDerivAt (fun t => (1 / 4) * dilogReal (t * (s - t)))
        ((1 / 4) * ((if x * (s - x) = 0 then 1
          else -Real.log (1 - x * (s - x)) / (x * (s - x))) * (s - 2 * x))) x :=
      (HasDerivAt.comp (h := fun t => t * (s - t)) x
        (hasDerivAt_dilogReal ha4_lt) ha4).const_mul (1 / 4)
    refine (((ht1.fun_add ht2).fun_sub ht3).fun_add ht4).congr_deriv ?_
    by_cases hx0 : x = 0
    · subst hx0
      simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_mul, ↓reduceIte, sub_zero, mul_zero]
      field_simp [hs_ne]
      nlinarith [hs_sq]
    · have h2_ne : -((x / (s - x)) ^ 3) ≠ 0 :=
        neg_ne_zero.mpr (pow_ne_zero 3 (div_ne_zero hx0 hdx_ne))
      have h3_ne : -x / (s - x) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0) hdx_ne
      have h4_ne : x * (s - x) ≠ 0 := mul_ne_zero hx0 hdx_ne
      simp only [hx0, h2_ne, h3_ne, h4_ne, ↓reduceIte]
      have hlog2 : Real.log (1 - -((x / (s - x)) ^ 3)) =
          3 * Real.log s + Real.log (1 - s * x + x ^ 2) - 3 * Real.log (s - x) := by
        have harg : 1 - -((x / (s - x)) ^ 3) =
            (s ^ 3 * (1 - s * x + x ^ 2)) / (s - x) ^ 3 := by
          field_simp [hdx_ne]
          calc (s - x) ^ 3 - -x ^ 3 = s * (s ^ 2 - 3 * s * x + 3 * x ^ 2) := by ring
            _ = s * (3 - 3 * s * x + 3 * x ^ 2) := by rw [hs_sq]
            _ = s * (s ^ 2 * (1 - s * x + x ^ 2)) := by rw [hs_sq]; ring
            _ = s ^ 3 * (1 - x * s + x ^ 2) := by ring
        rw [harg, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (ne_of_gt hQ_pos),
          Real.log_pow, Real.log_pow]
        push_cast
        ring
      have hlog3 : Real.log (1 - -x / (s - x)) = Real.log s - Real.log (s - x) := by
        have harg : 1 - -x / (s - x) = s / (s - x) := by
          field_simp [hdx_ne]
          ring
        rw [harg, Real.log_div hs_ne hdx_ne]
      have hlog4 : Real.log (1 - x * (s - x)) = Real.log (1 - s * x + x ^ 2) := by
        congr 1; ring
      rw [hlog2, hlog3, hlog4]
      field_simp [hx0, hdx_ne]
      ring
  have hconst := isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
    (fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hderiv x hx).deriv) hr hs_pos
  rw [hF0] at hconst
  exact hconst

private lemma cubic_integral (r : ℝ) (hr : r < 1) :
    -dilogReal r + (1 / 3) * dilogReal (r ^ 3) - 2 * dilogRe2Pi3 r = 0 := by
  let F : ℝ → ℝ := fun x => -dilogReal x + (1 / 3) * dilogReal (x ^ 3) - 2 * dilogRe2Pi3 x
  have hF0 : F 0 = 0 := by
    simp [F, dilogReal, dilogRe2Pi3]
  have hderiv : ∀ x ∈ Set.Iio (1 : ℝ), HasDerivAt F 0 x := by
    intro x hx
    have hx_lt : x < 1 := hx
    have hx3_lt : x ^ 3 < 1 := by
      have : 0 < (1 - x) * (1 + x + x ^ 2) := mul_pos (sub_pos.mpr hx_lt) (quad2Pi3_pos x)
      nlinarith
    have ht1 : HasDerivAt (fun t => -dilogReal t)
        (-(if x = 0 then 1 else -Real.log (1 - x) / x)) x :=
      (hasDerivAt_dilogReal hx_lt).fun_neg
    have hpow : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x :=
      (hasDerivAt_pow 3 x).congr_deriv (by ring)
    have ht2 : HasDerivAt (fun t => (1 / 3) * dilogReal (t ^ 3))
        ((1 / 3) * ((if x ^ 3 = 0 then 1 else -Real.log (1 - x ^ 3) / x ^ 3) * (3 * x ^ 2))) x :=
      (HasDerivAt.comp (h := fun t : ℝ => t ^ 3) x
        (hasDerivAt_dilogReal hx3_lt) hpow).const_mul (1 / 3)
    have ht3 : HasDerivAt (fun t => 2 * dilogRe2Pi3 t)
        (2 * (if x = 0 then -(1 / 2) else -(1 / 2) * (Real.log (1 + x + x ^ 2) / x))) x :=
      (hasDerivAt_dilogRe2Pi3 x).const_mul 2
    refine ((ht1.fun_add ht2).fun_sub ht3).congr_deriv ?_
    by_cases hx0 : x = 0
    · subst hx0; norm_num
    · have hx3_ne : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0
      simp only [hx0, hx3_ne, ↓reduceIte]
      have hlog : Real.log (1 - x ^ 3) = Real.log (1 - x) + Real.log (1 + x + x ^ 2) := by
        have hfac : 1 - x ^ 3 = (1 - x) * (1 + x + x ^ 2) := by ring
        rw [hfac, Real.log_mul (ne_of_gt (sub_pos.mpr hx_lt)) (ne_of_gt (quad2Pi3_pos x))]
      rw [hlog]
      field_simp [hx0]
      ring
  have hconst := isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
    (fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hderiv x hx).deriv) hr (by norm_num : (0 : ℝ) < 1)
  rw [hF0] at hconst
  exact hconst

/-! ### Part 4: Equivalence of integral and complex power-series dilogarithms on `|r| < 1` -/

private noncomputable def dilogReUnit (u : ℂ) (r : ℝ) : ℝ :=
  -(1 / 2) * ∫ t in (0 : ℝ)..r, Real.log (1 - 2 * u.re * t + t ^ 2) / t

private lemma quadUnit_pos {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : |t| < 1) :
    0 < 1 - 2 * u.re * t + t ^ 2 := by
  have hre : |u.re| ≤ 1 := by
    calc |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
      _ = 1 := hu
  have habs : u.re * t ≤ |t| := by
    calc u.re * t ≤ |u.re * t| := le_abs_self _
      _ = |u.re| * |t| := abs_mul _ _
      _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hre (abs_nonneg t)
      _ = |t| := one_mul _
  nlinarith [sq_abs t, sq_pos_of_pos (sub_pos.mpr ht)]

private lemma hasDerivAt_quadUnit (u : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - 2 * u.re * t + t ^ 2) (-(2 * u.re) + 2 * x) x := by
  have hq := hasDerivAt_quad 1 (-(2 * u.re)) 1 x
  have heq : (fun t : ℝ => 1 + -(2 * u.re) * t + 1 * t ^ 2) =
      (fun t : ℝ => 1 - 2 * u.re * t + t ^ 2) := by ext t; ring
  rw [heq] at hq
  exact hq.congr_deriv (by ring)

private lemma hasDerivAt_dilogReUnit {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : |r| < 1) :
    HasDerivAt (dilogReUnit u)
      (if r = 0 then u.re else -(1 / 2) * (Real.log (1 - 2 * u.re * r + r ^ 2) / r)) r := by
  have h1 : HasDerivAt (fun t : ℝ => Real.log (1 - 2 * u.re * t + t ^ 2)) (-(2 * u.re)) 0 :=
    ((hasDerivAt_quadUnit u 0).log (by norm_num)).congr_deriv (by ring)
  have hcont : ContinuousOn (fun t : ℝ => Real.log (1 - 2 * u.re * t + t ^ 2)) (Set.Ioo (-1) 1) := by
    intro t ht
    have hc : ContinuousAt (fun t : ℝ => 1 - 2 * u.re * t + t ^ 2) t := by fun_prop
    exact (hc.log (ne_of_gt (quadUnit_pos hu (abs_lt.mpr ht)))).continuousWithinAt
  have hr_mem : r ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hr
  have hsub : Set.uIcc 0 r ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro t ht
    rcases Set.mem_uIcc.mp ht with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> constructor <;> linarith [hr_mem.1, hr_mem.2]
  have hint := hasDerivAt_integral_div isOpen_Ioo hcont (by simp) h1 hr_mem hsub
  exact (hint.const_mul (-(1 / 2 : ℝ))).congr_deriv (by split_ifs <;> ring)

private lemma hasDerivAt_pow_series {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1)
    {r : ℝ} (hr : |r| < 1) :
    HasDerivAt (fun x : ℝ => ∑' n : ℕ, c n * x ^ (n + 1) / (n + 1 : ℝ))
      (∑' n : ℕ, c n * r ^ n) r := by
  set R : ℝ := (|r| + 1) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith [abs_nonneg r]
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have hr_lt : |r| < R := by dsimp [R]; linarith
  have hu : Summable (fun n : ℕ => R ^ n) := summable_geometric_of_lt_one (le_of_lt hR_pos) hR_lt
  have hg : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-R) R →
      HasDerivAt (fun x => c n * x ^ (n + 1) / (n + 1 : ℝ)) (c n * y ^ n) y := by
    intro n y _
    have h1 : HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * y ^ n) y := by
      simpa using hasDerivAt_pow (n + 1) y
    have h2 := (h1.const_mul (c n)).div_const (n + 1 : ℝ)
    refine h2.congr_deriv ?_
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hn]
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-R) R → ‖c n * y ^ n‖ ≤ R ^ n := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hy_le : |y| ≤ R := le_of_lt (abs_lt.mpr hy)
    calc |c n| * |y| ^ n ≤ 1 * R ^ n :=
          mul_le_mul (hc n) (pow_le_pow_left₀ (abs_nonneg y) hy_le n) (by positivity) (by norm_num)
      _ = R ^ n := one_mul _
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR_pos⟩
  have hg0 : Summable (fun n : ℕ => c n * (0 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) := by
    simp [summable_zero]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' h0_mem hg0
    (abs_lt.mp hr_lt)

private lemma hasDerivAt_dilog_series {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1)
    {r : ℝ} (hr : |r| < 1) :
    HasDerivAt (fun x : ℝ => ∑' n : ℕ, c n * x ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      (∑' n : ℕ, c n * r ^ n / (n + 1 : ℝ)) r := by
  set R : ℝ := (|r| + 1) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith [abs_nonneg r]
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have hr_lt : |r| < R := by dsimp [R]; linarith
  have hu : Summable (fun n : ℕ => R ^ n) := summable_geometric_of_lt_one (le_of_lt hR_pos) hR_lt
  have hg : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-R) R →
      HasDerivAt (fun x => c n * x ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
        (c n * y ^ n / (n + 1 : ℝ)) y := by
    intro n y _
    have h1 : HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * y ^ n) y := by
      simpa using hasDerivAt_pow (n + 1) y
    have h2 := (h1.const_mul (c n)).div_const ((n + 1 : ℝ) ^ 2)
    refine h2.congr_deriv ?_
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hn]
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-R) R → ‖c n * y ^ n / (n + 1 : ℝ)‖ ≤ R ^ n := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow]
    have hy_le : |y| ≤ R := le_of_lt (abs_lt.mpr hy)
    have hn1 : (1 : ℝ) ≤ |(n + 1 : ℝ)| := by
      rw [abs_of_pos (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc |c n| * |y| ^ n / |(n + 1 : ℝ)|
        ≤ |c n| * |y| ^ n / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hn1
      _ = |c n| * |y| ^ n := div_one _
      _ ≤ 1 * R ^ n :=
          mul_le_mul (hc n) (pow_le_pow_left₀ (abs_nonneg y) hy_le n) (by positivity) (by norm_num)
      _ = R ^ n := one_mul _
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR_pos⟩
  have hg0 : Summable (fun n : ℕ => c n * (0 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) := by
    simp [summable_zero]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' h0_mem hg0
    (abs_lt.mp hr_lt)

private lemma log_quadUnit_eq_tsum {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : |r| < 1) :
    -(1 / 2) * Real.log (1 - 2 * u.re * r + r ^ 2) =
      ∑' n : ℕ, (u ^ (n + 1)).re * r ^ (n + 1) / (n + 1 : ℝ) := by
  have hc : ∀ n : ℕ, |(u ^ (n + 1)).re| ≤ 1 := by
    intro n
    calc |(u ^ (n + 1)).re| ≤ ‖u ^ (n + 1)‖ := Complex.abs_re_le_norm _
      _ = ‖u‖ ^ (n + 1) := norm_pow u (n + 1)
      _ = 1 := by rw [hu, one_pow]
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq u
    rw [hu, one_pow] at h
    simpa [Complex.normSq_apply, sq] using h
  have hderiv_eq : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      deriv (fun t : ℝ => -(1 / 2) * Real.log (1 - 2 * u.re * t + t ^ 2)) x =
      deriv (fun t : ℝ => ∑' n : ℕ, (u ^ (n + 1)).re * t ^ (n + 1) / (n + 1 : ℝ)) x := by
    intro x hx
    have hx_abs : |x| < 1 := abs_lt.mpr hx
    have hQ : 0 < 1 - 2 * u.re * x + x ^ 2 := quadUnit_pos hu hx_abs
    have hlhs : HasDerivAt (fun t : ℝ => -(1 / 2) * Real.log (1 - 2 * u.re * t + t ^ 2))
        ((u.re - x) / (1 - 2 * u.re * x + x ^ 2)) x :=
      (((hasDerivAt_quadUnit u x).log (ne_of_gt hQ)).const_mul (-(1 / 2 : ℝ))).congr_deriv
        (by field_simp [ne_of_gt hQ]; ring)
    have hrhs := hasDerivAt_pow_series hc hx_abs
    rw [hlhs.deriv, hrhs.deriv]
    have hnorm : ‖(x : ℂ) * u‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu, mul_one]
      exact hx_abs
    have hgeom : HasSum (fun n : ℕ => u * ((x : ℂ) * u) ^ n) (u * (1 - (x : ℂ) * u)⁻¹) :=
      (hasSum_geometric_of_norm_lt_one hnorm).mul_left u
    have hgeom_re : HasSum (fun n : ℕ => (u * ((x : ℂ) * u) ^ n).re)
        (u * (1 - (x : ℂ) * u)⁻¹).re :=
      Complex.reCLM.hasSum hgeom
    have hterm : (fun n : ℕ => (u * ((x : ℂ) * u) ^ n).re) =
        (fun n : ℕ => (u ^ (n + 1)).re * x ^ n) := by
      ext n
      have h1 : u * ((x : ℂ) * u) ^ n = u ^ (n + 1) * ((x ^ n : ℝ) : ℂ) := by
        push_cast
        rw [mul_pow, pow_succ]
        ring
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hterm] at hgeom_re
    rw [hgeom_re.tsum_eq]
    have hnsq : Complex.normSq (1 - (x : ℂ) * u) = 1 - 2 * u.re * x + x ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im,
        Complex.one_im, Complex.mul_im]
      nlinarith [hu_sq]
    rw [Complex.inv_def, Complex.mul_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnsq]
    have hQ_ne : 1 - 2 * u.re * x + x ^ 2 ≠ 0 := ne_of_gt hQ
    rw [show u.re * ((1 - x * u.re) * (1 - 2 * u.re * x + x ^ 2)⁻¹ -
        -(0 - (x * u.im + 0)) * 0) -
        u.im * ((1 - x * u.re) * 0 + -(0 - (x * u.im + 0)) * (1 - 2 * u.re * x + x ^ 2)⁻¹) =
        (u.re - x * (u.re ^ 2 + u.im ^ 2)) / (1 - 2 * u.re * x + x ^ 2) by
      field_simp [hQ_ne]; ring]
    rw [hu_sq]
    ring
  have hdiff1 : DifferentiableOn ℝ
      (fun t : ℝ => -(1 / 2) * Real.log (1 - 2 * u.re * t + t ^ 2)) (Set.Ioo (-1) 1) := by
    intro x hx
    have hQ : 0 < 1 - 2 * u.re * x + x ^ 2 := quadUnit_pos hu (abs_lt.mpr hx)
    exact (((hasDerivAt_quadUnit u x).log (ne_of_gt hQ)).const_mul (-(1 / 2 : ℝ))).differentiableAt.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ
      (fun t : ℝ => ∑' n : ℕ, (u ^ (n + 1)).re * t ^ (n + 1) / (n + 1 : ℝ)) (Set.Ioo (-1) 1) := by
    intro x hx
    exact (hasDerivAt_pow_series hc (abs_lt.mpr hx)).differentiableAt.differentiableWithinAt
  have h0_eq : -(1 / 2 : ℝ) * Real.log (1 - 2 * u.re * 0 + (0 : ℝ) ^ 2) =
      ∑' n : ℕ, (u ^ (n + 1)).re * (0 : ℝ) ^ (n + 1) / (n + 1 : ℝ) := by
    simp
  exact isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo hdiff1 hdiff2 hderiv_eq
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1) h0_eq (abs_lt.mp hr)

private lemma dilogReUnit_eq_dilogC_re {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : |r| < 1) :
    dilogReUnit u r = (dilogC ((r : ℂ) * u)).re := by
  have hc : ∀ n : ℕ, |(u ^ (n + 1)).re| ≤ 1 := by
    intro n
    calc |(u ^ (n + 1)).re| ≤ ‖u ^ (n + 1)‖ := Complex.abs_re_le_norm _
      _ = ‖u‖ ^ (n + 1) := norm_pow u (n + 1)
      _ = 1 := by rw [hu, one_pow]
  have hseries_eq : ∀ x : ℝ, |x| < 1 →
      (dilogC ((x : ℂ) * u)).re =
        ∑' n : ℕ, (u ^ (n + 1)).re * x ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
    intro x hx
    unfold dilogC
    have hsum : Summable (fun n : ℕ => ((x : ℂ) * u) ^ (n + 1) / ((n + 1 : ℂ) ^ 2)) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => |x| ^ n)
        (summable_geometric_of_lt_one (abs_nonneg x) hx) ?_
      intro n
      rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu, mul_one,
        norm_pow]
      have hn : (1 : ℝ) ≤ ‖(n + 1 : ℂ)‖ ^ 2 := by
        have h1 : (1 : ℝ) ≤ ‖(n + 1 : ℂ)‖ := by
          have : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
            rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          rw [this]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      calc |x| ^ (n + 1) / ‖(n + 1 : ℂ)‖ ^ 2
          ≤ |x| ^ (n + 1) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hn
        _ = |x| ^ n * |x| := by rw [div_one, pow_succ]
        _ ≤ |x| ^ n * 1 := mul_le_mul_of_nonneg_left (le_of_lt hx) (by positivity)
        _ = |x| ^ n := mul_one _
    rw [Complex.re_tsum hsum]
    congr 1
    ext n
    have h1 : ((x : ℂ) * u) ^ (n + 1) / ((n + 1 : ℂ) ^ 2) =
        u ^ (n + 1) * (((x ^ (n + 1) / ((n + 1 : ℝ) ^ 2) : ℝ) : ℂ)) := by
      push_cast
      rw [mul_pow]
      ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [hseries_eq r hr]
  have hderiv_eq : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      deriv (dilogReUnit u) x =
      deriv (fun t : ℝ => ∑' n : ℕ, (u ^ (n + 1)).re * t ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) x := by
    intro x hx
    have hx_abs : |x| < 1 := abs_lt.mpr hx
    rw [(hasDerivAt_dilogReUnit hu hx_abs).deriv, (hasDerivAt_dilog_series hc hx_abs).deriv]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [↓reduceIte]
      have htsum : (∑' n : ℕ, (u ^ (n + 1)).re * (0 : ℝ) ^ n / (n + 1 : ℝ)) = u.re := by
        rw [tsum_eq_single 0]
        · simp
        · intro n hn
          simp [zero_pow hn]
      exact htsum.symm
    · simp only [hx0, ↓reduceIte]
      have hlog := log_quadUnit_eq_tsum hu hx_abs
      have hdiv : -(1 / 2) * (Real.log (1 - 2 * u.re * x + x ^ 2) / x) =
          (-(1 / 2) * Real.log (1 - 2 * u.re * x + x ^ 2)) / x := by ring
      rw [hdiv, hlog, ← tsum_div_const]
      congr 1
      ext n
      rw [pow_succ x n]
      field_simp [hx0]
  have hdiff1 : DifferentiableOn ℝ (dilogReUnit u) (Set.Ioo (-1) 1) :=
    fun x hx => (hasDerivAt_dilogReUnit hu (abs_lt.mpr hx)).differentiableAt.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ
      (fun t : ℝ => ∑' n : ℕ, (u ^ (n + 1)).re * t ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) (Set.Ioo (-1) 1) :=
    fun x hx => (hasDerivAt_dilog_series hc (abs_lt.mpr hx)).differentiableAt.differentiableWithinAt
  have h0_eq : dilogReUnit u 0 =
      ∑' n : ℕ, (u ^ (n + 1)).re * (0 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
    simp [dilogReUnit]
  exact isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo hdiff1 hdiff2 hderiv_eq
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1) h0_eq (abs_lt.mp hr)

private lemma dilogReal_eq_dilogC_re {x : ℝ} (hx : |x| < 1) :
    dilogReal x = (dilogC (x : ℂ)).re := by
  have h1 := dilogReUnit_eq_dilogC_re (u := (1 : ℂ)) (by simp) hx
  rw [mul_one] at h1
  rw [← h1]
  unfold dilogReal dilogReUnit
  have hint : ∫ t in (0 : ℝ)..x, Real.log (1 - 2 * (1 : ℂ).re * t + t ^ 2) / t =
      2 * ∫ t in (0 : ℝ)..x, Real.log (1 - t) / t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    have hsq : 1 - 2 * (1 : ℂ).re * t + t ^ 2 = (1 - t) ^ 2 := by
      simp; ring
    rw [hsq, Real.log_pow]
    push_cast
    ring
  rw [hint]
  ring

private lemma dilogRePi6_eq_dilogC_re {r : ℝ} (hr : |r| < 1) :
    dilogRePi6 r = (dilogC (((Real.sqrt 3 : ℂ) / 2 + Complex.I / 2) * (r : ℂ))).re := by
  let u : ℂ := (Real.sqrt 3 : ℂ) / 2 + Complex.I / 2
  have hu_re : u.re = Real.sqrt 3 / 2 := by simp [u]
  have hu_im : u.im = 1 / 2 := by simp [u]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hu_re, hu_im]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    nlinarith [norm_nonneg u]
  have h1 := dilogReUnit_eq_dilogC_re hu_norm hr
  have hcomm : (r : ℂ) * u = u * (r : ℂ) := mul_comm _ _
  rw [hcomm] at h1
  rw [← h1]
  unfold dilogRePi6 dilogReUnit
  congr 2
  ext t
  rw [hu_re]
  ring_nf

private lemma dilogRe2Pi3_eq_dilogC_re {r : ℝ} (hr : |r| < 1) :
    dilogRe2Pi3 r = (dilogC ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3))).re := by
  let u : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hu_eq : u = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    simp only [u]; congr 1; push_cast; ring
  have hu_norm : ‖u‖ = 1 := by
    rw [hu_eq, Complex.norm_exp_ofReal_mul_I]
  have hu_re : u.re = -(1 / 2) := by
    rw [hu_eq, Complex.exp_ofReal_mul_I_re]
    have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
  have h1 := dilogReUnit_eq_dilogC_re hu_norm hr
  rw [← h1]
  unfold dilogRe2Pi3 dilogReUnit
  congr 2
  ext t
  rw [hu_re]
  ring_nf

/-! ### Part 5: Power-series identities -/

private lemma lewin_series (r : ℝ)
    (hlo : (Real.sqrt 3 - Real.sqrt 7) / 2 < r) (hhi : r < Real.sqrt 3 / 2) :
    (-dilogC (((Real.sqrt 3 : ℂ) / 2 + Complex.I / 2) * (r : ℂ))
      + (1 / 12 : ℂ) * dilogC ((-((r / (Real.sqrt 3 - r)) ^ 3) : ℝ))
      - (3 / 4 : ℂ) * dilogC ((-r / (Real.sqrt 3 - r) : ℝ))
      + (1 / 4 : ℂ) * dilogC ((r * (Real.sqrt 3 - r) : ℝ))).re = 0 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hr_lt_s3 : r < Real.sqrt 3 := by linarith
  have hdx_pos : 0 < Real.sqrt 3 - r := sub_pos.mpr hr_lt_s3
  have hr_abs : |r| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have ha3_abs : |-r / (Real.sqrt 3 - r)| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos hdx_pos, div_lt_one hdx_pos, abs_lt]
    constructor <;> linarith
  have ha2_abs : |-((r / (Real.sqrt 3 - r)) ^ 3)| < 1 := by
    rw [abs_neg, abs_pow]
    have h1 : |r / (Real.sqrt 3 - r)| < 1 := by
      simpa [abs_div, abs_neg] using ha3_abs
    nlinarith [sq_nonneg |r / (Real.sqrt 3 - r)|, abs_nonneg (r / (Real.sqrt 3 - r))]
  have ha4_abs : |r * (Real.sqrt 3 - r)| < 1 := by
    rw [abs_lt]
    constructor
    · nlinarith [mul_pos (show 0 < r - (Real.sqrt 3 - Real.sqrt 7) / 2 by linarith)
        (show 0 < (Real.sqrt 3 + Real.sqrt 7) / 2 - r by linarith)]
    · nlinarith [sq_nonneg (r - Real.sqrt 3 / 2)]
  have hre : (-dilogC (((Real.sqrt 3 : ℂ) / 2 + Complex.I / 2) * (r : ℂ))
      + (1 / 12 : ℂ) * dilogC ((-((r / (Real.sqrt 3 - r)) ^ 3) : ℝ))
      - (3 / 4 : ℂ) * dilogC ((-r / (Real.sqrt 3 - r) : ℝ))
      + (1 / 4 : ℂ) * dilogC ((r * (Real.sqrt 3 - r) : ℝ))).re =
      -(dilogC (((Real.sqrt 3 : ℂ) / 2 + Complex.I / 2) * (r : ℂ))).re
      + (1 / 12 : ℝ) * (dilogC ((-((r / (Real.sqrt 3 - r)) ^ 3) : ℝ))).re
      - (3 / 4 : ℝ) * (dilogC ((-r / (Real.sqrt 3 - r) : ℝ))).re
      + (1 / 4 : ℝ) * (dilogC ((r * (Real.sqrt 3 - r) : ℝ))).re := by
    have hmul : ∀ (q : ℝ) (z : ℂ), ((q : ℂ) * z).re = q * z.re := fun q z => by
      simp [Complex.mul_re]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re]
    rw [show (1 / 12 : ℂ) = ((1 / 12 : ℝ) : ℂ) by norm_num,
      show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      hmul, hmul, hmul]
  rw [hre, ← dilogRePi6_eq_dilogC_re hr_abs, ← dilogReal_eq_dilogC_re ha2_abs,
    ← dilogReal_eq_dilogC_re ha3_abs, ← dilogReal_eq_dilogC_re ha4_abs]
  exact lewin_integral r hr_lt_s3

private lemma cubic_series (r : ℝ) (hr : |r| < 1) :
    (-dilogC (r : ℂ)
      + (1 / 3 : ℂ) * dilogC ((r ^ 3 : ℝ))
      - 2 * dilogC ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3))).re = 0 := by
  have hr3 : |r ^ 3| < 1 := by
    rw [abs_pow]
    nlinarith [sq_nonneg |r|, abs_nonneg r]
  have hr_lt : r < 1 := (abs_lt.mp hr).2
  have hre : (-dilogC (r : ℂ)
      + (1 / 3 : ℂ) * dilogC ((r ^ 3 : ℝ))
      - 2 * dilogC ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3))).re =
      -(dilogC (r : ℂ)).re
      + (1 / 3 : ℝ) * (dilogC ((r ^ 3 : ℝ))).re
      - 2 * (dilogC ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3))).re := by
    have hmul : ∀ (q : ℝ) (z : ℂ), ((q : ℂ) * z).re = q * z.re := fun q z => by
      simp [Complex.mul_re]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re]
    rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      hmul, hmul]
  rw [hre, ← dilogReal_eq_dilogC_re hr, ← dilogReal_eq_dilogC_re hr3,
    ← dilogRe2Pi3_eq_dilogC_re hr]
  exact cubic_integral r hr_lt

end OMA.P_mo_495045

theorem OMA.solution : type_of% @OMA.S_mo_495045.main :=
  ⟨OMA.P_mo_495045.lewin_integral,
   OMA.P_mo_495045.lewin_series,
   OMA.P_mo_495045.cubic_integral,
   OMA.P_mo_495045.cubic_series⟩
