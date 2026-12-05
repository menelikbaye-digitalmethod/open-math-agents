import OMAStatements.S_mo_475054
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
Disproof of `OMA.S_mo_475054.main` (MathOverflow 475054: Bounded solutions of nonlinear
third-order ODEs `x''' = -f(x)`).

Proof overview (for any locally Lipschitz `f : ℝ → ℝ`):
1. Any bounded solution `x` on `[0, ∞)` has bounded `x''' = -f(x)`, hence bounded `x', x''`
   by elementary 3rd-order FTC (Landau–Kolmogorov).
2. The Lyapunov functional `E(t) = x'(t) x''(t) + ∫_0^{x(t)} f(s) ds` satisfies
   `E'(t) = (x''(t))² ≥ 0` and is bounded above, forcing `x''(t) → 0` and `x'(t) → 0` as `t → ∞`.
3. The explicit shear splitting `T_h(y₀, y₁, y₂) = (y₀ + h y₁, y₁ + h y₂, y₂ - h f(y₀ + h y₁))`
   is a composition of three coordinate shears, hence preserves 3D Lebesgue measure exactly
   (by Fubini + 1D translation invariance, with no Jacobians).
4. By countable monotonicity of outer measure on `[0, 1]³`, a positive-measure set `F_k`
   has uniform bound `|x_p(t)| ≤ M` and satisfies `|x_p'(k)|, |x_p''(k)| ≤ ε` at some time `k ≥ 1`.
5. Discrete Grönwall shows `T_{k/N}^N(p)` approximates `(x_p(k), x_p'(k), x_p''(k))` within `ε`
   uniformly on `F_k`, placing `T_{k/N}^N(F_k)` inside `[-M-1, M+1] × [-2ε, 2ε]²` of volume
   `32(M+1)ε² < vol(F_k)`, contradicting measure preservation of `T_{k/N}^N`.
-/

open scoped Topology ENNReal NNReal
open MeasureTheory Filter Set OMA.S_mo_475054

namespace MO475054

/-! ### Section 1: Local Lipschitzness on compact intervals & boundedness -/

/-- A locally Lipschitz function `f : ℝ → ℝ` is globally Lipschitz on every compact `[-R, R]`. -/
lemma locallyLipschitz_lipschitzOn_Icc {f : ℝ → ℝ} (hf : LocallyLipschitz f) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ Icc (-R) R, ∀ b ∈ Icc (-R) R, |f a - f b| ≤ L * |a - b| := by
  have hopen : ∀ x : ℝ, ∃ (K : ℝ≥0) (r : ℝ), 0 < r ∧ LipschitzOnWith K f (Metric.ball x r) := by
    intro x
    obtain ⟨K, t, ht, hlip⟩ := hf x
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨K, r, hr, hlip.mono hsub⟩
  choose K r hr hlip using hopen
  have hsub : Icc (-R) R ⊆ ⋃ x ∈ Icc (-R) R, Metric.ball x (r x / 2) := fun x hx =>
    mem_biUnion hx (Metric.mem_ball_self (half_pos (hr x)))
  obtain ⟨s, _, hs_fin, hs_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball) hsub
  let sf : Finset ℝ := hs_fin.toFinset
  have hsf_cov : Icc (-R) R ⊆ ⋃ x ∈ sf, Metric.ball x (r x / 2) := by
    intro x hx
    obtain ⟨y, hy_s, hxy⟩ := mem_iUnion₂.mp (hs_cov hx)
    exact mem_iUnion₂.mpr ⟨y, hs_fin.mem_toFinset.mpr hy_s, hxy⟩
  have hsf_ne : sf.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
    have := hsf_cov h0
    simp [hemp] at this
  let δ : ℝ := sf.inf' hsf_ne (fun x => r x / 2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hsf_ne).mpr fun x _ => half_pos (hr x)
  let Kmax : ℝ := sf.sup' hsf_ne (fun x => (K x : ℝ))
  have hKmax_nn : 0 ≤ Kmax := by
    obtain ⟨x₀, hx₀⟩ := hsf_ne
    exact le_trans (K x₀).coe_nonneg (Finset.le_sup' (fun x => (K x : ℝ)) hx₀)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous.continuousOn (s := Icc (-R) R))
  have hM_nn : 0 ≤ M := by
    have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
    exact le_trans (norm_nonneg (f 0)) (hM 0 h0)
  let L : ℝ := max Kmax (2 * M / δ)
  refine ⟨L, le_trans hKmax_nn (le_max_left _ _), fun a ha b hb => ?_⟩
  by_cases hclose : |a - b| < δ
  · obtain ⟨x, hx_s, ha_ball⟩ := mem_iUnion₂.mp (hsf_cov ha)
    have hδ_le : δ ≤ r x / 2 := Finset.inf'_le (fun y => r y / 2) hx_s
    have ha_in : a ∈ Metric.ball x (r x) :=
      Metric.ball_subset_ball (by linarith [hr x]) ha_ball
    have hb_in : b ∈ Metric.ball x (r x) := by
      rw [Metric.mem_ball] at ha_ball ⊢
      have htri : dist b x ≤ dist b a + dist a x := dist_triangle b a x
      have hdab : dist b a = |a - b| := by rw [dist_comm, Real.dist_eq]
      linarith
    have h1 := (hlip x).dist_le_mul a ha_in b hb_in
    rw [Real.dist_eq, Real.dist_eq] at h1
    have hKx_le : (K x : ℝ) ≤ L :=
      le_trans (Finset.le_sup' (fun y => (K y : ℝ)) hx_s) (le_max_left _ _)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hKx_le (abs_nonneg _))
  · push Not at hclose
    have haM : |f a| ≤ M := by simpa [Real.norm_eq_abs] using hM a ha
    have hbM : |f b| ≤ M := by simpa [Real.norm_eq_abs] using hM b hb
    have hdiff : |f a - f b| ≤ 2 * M := by linarith [abs_sub (f a) (f b)]
    have h2 : 2 * M ≤ (2 * M / δ) * |a - b| := by
      calc 2 * M = (2 * M / δ) * δ := by field_simp
        _ ≤ (2 * M / δ) * |a - b| := mul_le_mul_of_nonneg_left hclose (by positivity)
    exact le_trans hdiff (le_trans h2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))

lemma continuous_bound_Icc {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-R) R, |f s| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc (-R) R))
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  exact le_trans (by simpa [Real.norm_eq_abs] using hC s hs) (le_max_left _ _)

/-! ### Section 2: Elementary Taylor remainders & Landau–Kolmogorov bounds -/

lemma sol_continuousOn {f x v a : ℝ → ℝ} (hsol : IsThirdOrderSol f x v a) :
    ContinuousOn x (Ici 0) ∧ ContinuousOn v (Ici 0) ∧ ContinuousOn a (Ici 0) :=
  ⟨fun t ht => (hsol.1 t ht).continuousAt.continuousWithinAt,
   fun t ht => (hsol.2.1 t ht).continuousAt.continuousWithinAt,
   fun t ht => (hsol.2.2 t ht).continuousAt.continuousWithinAt⟩

lemma taylor_rem_2 {f x v a : ℝ → ℝ} (hsol : IsThirdOrderSol f x v a)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    x (t + h) - x t - h * v t = ∫ s in (0 : ℝ)..h, (h - s) * a (t + s) := by
  let g : ℝ → ℝ := fun s => x (t + s) + (h - s) * v (t + s)
  have hg_deriv : ∀ s ∈ uIcc 0 h, HasDerivAt g ((h - s) * a (t + s)) s := by
    intro s hs
    rw [uIcc_of_le hh] at hs
    have hts : 0 ≤ t + s := by linarith [hs.1]
    have hd_shift : HasDerivAt (fun u : ℝ => t + u) 1 s := by
      simpa using (hasDerivAt_id s).const_add t
    have hdx : HasDerivAt (fun u => x (t + u)) (v (t + s)) s := by
      simpa [Function.comp_def] using (hsol.1 (t + s) hts).comp s hd_shift
    have hdv : HasDerivAt (fun u => v (t + u)) (a (t + s)) s := by
      simpa [Function.comp_def] using (hsol.2.1 (t + s) hts).comp s hd_shift
    have hdh : HasDerivAt (fun u => h - u) (-1) s := by
      simpa using (hasDerivAt_const s h).fun_sub (hasDerivAt_id s)
    have htot := hdx.fun_add (hdh.fun_mul hdv)
    have hval : v (t + s) + ((-1) * v (t + s) + (h - s) * a (t + s)) = (h - s) * a (t + s) := by ring
    rwa [hval] at htot
  have ha_cont : ContinuousOn (fun s => (h - s) * a (t + s)) (uIcc 0 h) := by
    rw [uIcc_of_le hh]
    refine (continuous_const.sub continuous_id).continuousOn.mul ?_
    exact (sol_continuousOn hsol).2.2.comp (continuous_const.add continuous_id).continuousOn
      fun s hs => by change 0 ≤ t + s; linarith [hs.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv ha_cont.intervalIntegrable
  rw [hftc]
  simp only [g, sub_self, zero_mul, add_zero, sub_zero]
  ring

lemma taylor_rem_3 {f x v a : ℝ → ℝ} (hf : Continuous f) (hsol : IsThirdOrderSol f x v a)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    x (t + h) - x t - h * v t - (h ^ 2 / 2) * a t =
      ∫ s in (0 : ℝ)..h, ((h - s) ^ 2 / 2) * (-f (x (t + s))) := by
  let g : ℝ → ℝ := fun s => x (t + s) + (h - s) * v (t + s) + ((h - s) ^ 2 / 2) * a (t + s)
  have hg_deriv : ∀ s ∈ uIcc 0 h, HasDerivAt g (((h - s) ^ 2 / 2) * (-f (x (t + s)))) s := by
    intro s hs
    rw [uIcc_of_le hh] at hs
    have hts : 0 ≤ t + s := by linarith [hs.1]
    have hd_shift : HasDerivAt (fun u : ℝ => t + u) 1 s := by
      simpa using (hasDerivAt_id s).const_add t
    have hdx : HasDerivAt (fun u => x (t + u)) (v (t + s)) s := by
      simpa [Function.comp_def] using (hsol.1 (t + s) hts).comp s hd_shift
    have hdv : HasDerivAt (fun u => v (t + u)) (a (t + s)) s := by
      simpa [Function.comp_def] using (hsol.2.1 (t + s) hts).comp s hd_shift
    have hda : HasDerivAt (fun u => a (t + u)) (-f (x (t + s))) s := by
      simpa [Function.comp_def] using (hsol.2.2 (t + s) hts).comp s hd_shift
    have hdh : HasDerivAt (fun u => h - u) (-1) s := by
      simpa using (hasDerivAt_const s h).fun_sub (hasDerivAt_id s)
    have hdh2 : HasDerivAt (fun u => (h - u) ^ 2 / 2) (-(h - s)) s := by
      have h1 := (hdh.fun_pow 2).div_const 2
      have hv : ((2 : ℕ) : ℝ) * (h - s) ^ (2 - 1) * (-1) / 2 = -(h - s) := by norm_num; ring
      rwa [hv] at h1
    have htot := (hdx.fun_add (hdh.fun_mul hdv)).fun_add (hdh2.fun_mul hda)
    have hval : (v (t + s) + ((-1) * v (t + s) + (h - s) * a (t + s))) +
        ((-(h - s)) * a (t + s) + ((h - s) ^ 2 / 2) * (-f (x (t + s)))) =
        ((h - s) ^ 2 / 2) * (-f (x (t + s))) := by ring
    rwa [hval] at htot
  have hint_cont : ContinuousOn (fun s => ((h - s) ^ 2 / 2) * (-f (x (t + s)))) (uIcc 0 h) := by
    rw [uIcc_of_le hh]
    refine (((continuous_const.sub continuous_id).pow 2).div_const 2).continuousOn.mul ?_
    have hnf : Continuous (fun u => -f u) := continuous_neg.comp hf
    exact hnf.comp_continuousOn
      ((sol_continuousOn hsol).1.comp (continuous_const.add continuous_id).continuousOn
        fun s hs => by change 0 ≤ t + s; linarith [hs.1])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint_cont.intervalIntegrable
  rw [hftc]
  simp only [g, sub_self, zero_mul, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div]
  ring

lemma abs_taylor_rem_3_le {f x v a : ℝ → ℝ} (hf : Continuous f) (hsol : IsThirdOrderSol f x v a)
    {C t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hfC : ∀ s ≥ 0, |f (x s)| ≤ C) :
    |x (t + h) - x t - h * v t - (h ^ 2 / 2) * a t| ≤ (h ^ 3 / 6) * C := by
  rw [taylor_rem_3 hf hsol ht hh]
  have hbound : ∀ s ∈ Ioc (0 : ℝ) h,
      ‖((h - s) ^ 2 / 2) * (-f (x (t + s)))‖ ≤ ((h - s) ^ 2 / 2) * C := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hfC (t + s) (by linarith [hs.1])) (by positivity)
  have hcont : ContinuousOn (fun s => ((h - s) ^ 2 / 2) * C) (uIcc 0 h) :=
    (((continuous_const.sub continuous_id).pow 2).div_const 2 |>.mul continuous_const).continuousOn
  have hle := intervalIntegral.norm_integral_le_of_norm_le hh
    (Eventually.of_forall hbound) (hcont.intervalIntegrable (μ := volume))
  have hcalc : ∫ s in (0 : ℝ)..h, ((h - s) ^ 2 / 2) * C = (h ^ 3 / 6) * C := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) h,
        HasDerivAt (fun u => -((h - u) ^ 3 / 6) * C) (((h - s) ^ 2 / 2) * C) s := by
      intro s _
      have h1 : HasDerivAt (fun u => h - u) (-1) s := by
        simpa using (hasDerivAt_const s h).fun_sub (hasDerivAt_id s)
      have h2 := ((h1.fun_pow 3).div_const 6).neg.mul_const C
      have hv : -(((3 : ℕ) : ℝ) * (h - s) ^ (3 - 1) * (-1) / 6) * C = ((h - s) ^ 2 / 2) * C := by
        norm_num; ring
      rwa [hv] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    ring
  simpa [Real.norm_eq_abs, hcalc] using hle

/-- Uniform Landau–Kolmogorov bounds on `v = x'` and `a = x''` from bounds on `x` and `f(x)`. -/
lemma landau_kolmogorov {f x v a : ℝ → ℝ} (hf : Continuous f) (hsol : IsThirdOrderSol f x v a)
    {M C : ℝ} (hC : 0 ≤ C)
    (hxM : ∀ t ≥ 0, |x t| ≤ M) (hfC : ∀ t ≥ 0, |f (x t)| ≤ C) :
    ∀ t ≥ 0, |v t| ≤ 4 * M + 2 * C ∧ |a t| ≤ 4 * M + 2 * C := by
  intro t ht
  have hr1 := abs_taylor_rem_3_le hf hsol ht zero_le_one hfC
  have hr2 := abs_taylor_rem_3_le hf hsol ht (by norm_num : (0 : ℝ) ≤ 2) hfC
  set R1 := x (t + 1) - x t - 1 * v t - (1 ^ 2 / 2) * a t
  set R2 := x (t + 2) - x t - 2 * v t - (2 ^ 2 / 2) * a t
  have ha_eq : a t = (x (t + 2) - 2 * x (t + 1) + x t) - (R2 - 2 * R1) := by
    simp only [R1, R2]; ring
  have hv_eq : v t = (x (t + 1) - x t) - (1 / 2) * a t - R1 := by
    simp only [R1]; ring
  have hx0 := hxM t ht
  have hx1 := hxM (t + 1) (by linarith)
  have hx2 := hxM (t + 2) (by linarith)
  have hr1' : |R1| ≤ C / 6 := by
    have : (1 : ℝ) ^ 3 / 6 * C = C / 6 := by ring
    rwa [this] at hr1
  have hr2' : |R2| ≤ 4 * C / 3 := by
    have : (2 : ℝ) ^ 3 / 6 * C = 4 * C / 3 := by ring
    rwa [this] at hr2
  have ha_bd : |a t| ≤ 4 * M + (5 / 3 : ℝ) * C := by
    rw [ha_eq]
    have h1 : |x (t + 2) - 2 * x (t + 1) + x t| ≤ 4 * M := by
      have t1 := abs_add_le (x (t + 2) - 2 * x (t + 1)) (x t)
      have t2 := abs_sub (x (t + 2)) (2 * x (t + 1))
      have t3 : |2 * x (t + 1)| = 2 * |x (t + 1)| := by rw [abs_mul, abs_of_pos zero_lt_two]
      linarith
    have h2 : |R2 - 2 * R1| ≤ (5 / 3 : ℝ) * C := by
      have t1 := abs_sub R2 (2 * R1)
      have t2 : |2 * R1| = 2 * |R1| := by rw [abs_mul, abs_of_pos zero_lt_two]
      linarith
    linarith [abs_sub (x (t + 2) - 2 * x (t + 1) + x t) (R2 - 2 * R1)]
  have hv_bd : |v t| ≤ 4 * M + C := by
    rw [hv_eq]
    have h1 : |x (t + 1) - x t| ≤ 2 * M := by linarith [abs_sub (x (t + 1)) (x t)]
    have h2 : |(1 / 2 : ℝ) * a t| ≤ 2 * M + (5 / 6 : ℝ) * C := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    have t1 := abs_sub ((x (t + 1) - x t) - (1 / 2) * a t) R1
    have t2 := abs_sub (x (t + 1) - x t) ((1 / 2) * a t)
    linarith
  exact ⟨by linarith, by linarith⟩

/-! ### Section 3: Lyapunov functional `E(t) = v(t) a(t) + ∫_0^{x(t)} f` forces `a(t), v(t) → 0` -/

lemma tendsto_v_a_zero {f x v a : ℝ → ℝ} (hf : Continuous f) (hsol : IsThirdOrderSol f x v a)
    {M : ℝ} (hM : 0 ≤ M) (hxM : ∀ t ≥ 0, |x t| ≤ M) :
    ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, |v t| ≤ ε ∧ |a t| ≤ ε := by
  obtain ⟨C, hC, hfC⟩ := continuous_bound_Icc hf (R := M)
  have hf_sol : ∀ t ≥ 0, |f (x t)| ≤ C := fun t ht =>
    hfC (x t) (abs_le.mp (hxM t ht))
  have hlk := landau_kolmogorov hf hsol hC hxM hf_sol
  let C₁ : ℝ := 4 * M + 2 * C
  let F : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, f s
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (f u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
      (hf.stronglyMeasurableAtFilter volume (𝓝 u)) hf.continuousAt
  let E : ℝ → ℝ := fun t => v t * a t + F (x t)
  have hE_deriv : ∀ t ≥ 0, HasDerivAt E ((a t) ^ 2) t := by
    intro t ht
    have h1 := (hsol.2.1 t ht).fun_mul (hsol.2.2 t ht)
    have h2 : HasDerivAt (fun u => F (x u)) (f (x t) * v t) t := by
      simpa [Function.comp_def] using (hF_deriv (x t)).comp t (hsol.1 t ht)
    have htot := h1.fun_add h2
    have hval : a t * a t + v t * (-f (x t)) + f (x t) * v t = (a t) ^ 2 := by ring
    rwa [hval] at htot
  have hE_diff : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      E t₂ - E t₁ = ∫ s in t₁..t₂, (a s) ^ 2 := by
    intro t₁ t₂ ht₁ hle
    have hcont : ContinuousOn (fun s => (a s) ^ 2) (uIcc t₁ t₂) := by
      rw [uIcc_of_le hle]
      exact ((sol_continuousOn hsol).2.2.mono fun s hs => le_trans ht₁ hs.1).pow 2
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hE_deriv s (by rw [uIcc_of_le hle] at hs; linarith [hs.1]))
      hcont.intervalIntegrable
  have hE_mono : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → E t₁ ≤ E t₂ := by
    intro t₁ t₂ ht₁ hle
    have hd := hE_diff ht₁ hle
    have hnn : 0 ≤ ∫ s in t₁..t₂, (a s) ^ 2 :=
      intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
    linarith
  have hE_bdd : ∃ K : ℝ, ∀ t ≥ 0, E t ≤ K := by
    refine ⟨C₁ ^ 2 + M * C, fun t ht => ?_⟩
    have h1 : |v t * a t| ≤ C₁ ^ 2 := by
      rw [abs_mul]
      have ⟨hv, ha⟩ := hlk t ht
      calc |v t| * |a t| ≤ C₁ * C₁ := mul_le_mul hv ha (abs_nonneg _) (by positivity)
        _ = C₁ ^ 2 := (sq C₁).symm
    have h2 : |F (x t)| ≤ M * C := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
        (a := 0) (b := x t) fun s hs => by
          rw [Real.norm_eq_abs]
          refine hfC s ?_
          rw [mem_Icc]
          have hxt := abs_le.mp (hxM t ht)
          rw [mem_uIoc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [sub_zero, Real.norm_eq_abs] at hle
      have hMC : C * |x t| ≤ M * C := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hxM t ht) hC
      exact le_trans hle hMC
    linarith [le_abs_self (v t * a t), le_abs_self (F (x t))]
  -- Step 1: show a(t) → 0 as t → ∞
  have ha_tend : ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, |a t| ≤ ε := by
    intro ε hε
    let δ : ℝ := ε / (2 * (C + 1))
    have hδ : 0 < δ := by positivity
    let η : ℝ := δ * (ε / 2) ^ 2
    have hη : 0 < η := by positivity
    let S : Set ℝ := E '' Ici 0
    have hS_ne : S.Nonempty := ⟨E 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩
    have hS_bdd : BddAbove S := by
      obtain ⟨K, hK⟩ := hE_bdd
      exact ⟨K, by rintro _ ⟨t, ht, rfl⟩; exact hK t ht⟩
    let L : ℝ := sSup S
    have hlt : L - η < L := by linarith
    obtain ⟨_, ⟨T, hT, rfl⟩, hET⟩ := exists_lt_of_lt_csSup hS_ne hlt
    rw [mem_Ici] at hT
    refine ⟨T, hT, fun t ht => ?_⟩
    by_contra hgt
    push Not at hgt
    have ha_ge : ∀ s ∈ Icc t (t + δ), ε / 2 ≤ |a s| := by
      intro s hs
      have hcont : ContinuousOn (fun u => -f (x u)) (uIcc t s) := by
        rw [uIcc_of_le hs.1]
        exact (continuous_neg.comp hf).comp_continuousOn
          ((sol_continuousOn hsol).1.mono fun u hu => Set.mem_Ici.mpr (by linarith [hu.1, hT, ht]))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hsol.2.2 u (by rw [uIcc_of_le hs.1] at hu; linarith [hu.1, hT, ht]))
        hcont.intervalIntegrable
      have hdiff_le : |a s - a t| ≤ C * (s - t) := by
        rw [← hftc]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
          (a := t) (b := s) fun u hu => by
            rw [Real.norm_eq_abs, abs_neg]
            rw [uIoc_of_le hs.1] at hu
            exact hf_sol u (by linarith [hu.1, hT, ht])
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1), mul_comm] using hle
      have hCδ : C * (s - t) ≤ ε / 2 := by
        have hst : s - t ≤ δ := by linarith [hs.2]
        calc C * (s - t) ≤ C * δ := mul_le_mul_of_nonneg_left hst hC
          _ ≤ (C + 1) * (ε / (2 * (C + 1))) := by nlinarith [hδ]
          _ = ε / 2 := by field_simp
      have htri : |a t| - |a s| ≤ |a s - a t| := by
        have := abs_sub_abs_le_abs_sub (a t) (a s)
        rwa [abs_sub_comm] at this
      linarith
    have hint_ge : η ≤ E (t + δ) - E t := by
      rw [hE_diff (by linarith) (by linarith)]
      have hcont_a2 : ContinuousOn (fun s => (a s) ^ 2) (uIcc t (t + δ)) := by
        rw [uIcc_of_le (by linarith)]
        exact ((sol_continuousOn hsol).2.2.mono fun s hs => Set.mem_Ici.mpr (by linarith [hs.1, hT, ht])).pow 2
      have hmono := intervalIntegral.integral_mono_on (by linarith : t ≤ t + δ)
        (intervalIntegrable_const (μ := volume)) hcont_a2.intervalIntegrable fun s hs => by
          have h1 := ha_ge s hs
          have h2 : (ε / 2) ^ 2 ≤ |a s| ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          rwa [sq_abs] at h2
      simpa [η, mul_comm] using hmono
    have hET_le : E T ≤ E t := hE_mono hT ht
    have hE_le_L : E (t + δ) ≤ L := le_csSup hS_bdd ⟨t + δ, Set.mem_Ici.mpr (by linarith), rfl⟩
    linarith
  -- Step 2: deduce v(t) → 0 as t → ∞ using 2nd-order Taylor remainder
  intro ε hε
  let h : ℝ := (4 * M + 1) / ε
  have hh : 0 < h := by positivity
  obtain ⟨T₁, hT₁, ha₁⟩ := ha_tend (min ε (ε / h)) (lt_min hε (div_pos hε hh))
  refine ⟨T₁, hT₁, fun t ht => ?_⟩
  have hat_le : |a t| ≤ ε := le_trans (ha₁ t ht) (min_le_left _ _)
  have hvt_le : |v t| ≤ ε := by
    have hrem := taylor_rem_2 hsol (by linarith : 0 ≤ t) hh.le
    have hbound : ∀ s ∈ Ioc (0 : ℝ) h,
        ‖(h - s) * a (t + s)‖ ≤ (h - s) * (ε / h) := by
      intro s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hs.2])]
      exact mul_le_mul_of_nonneg_left
        (le_trans (ha₁ (t + s) (by linarith [hs.1])) (min_le_right _ _)) (by linarith [hs.2])
    have hcont : ContinuousOn (fun s => (h - s) * (ε / h)) (uIcc 0 h) :=
      ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le hh.le
      (Eventually.of_forall hbound) (hcont.intervalIntegrable (μ := volume))
    have hcalc : ∫ s in (0 : ℝ)..h, (h - s) * (ε / h) = (h ^ 2 / 2) * (ε / h) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) h,
          HasDerivAt (fun u => -((h - u) ^ 2 / 2) * (ε / h)) ((h - s) * (ε / h)) s := by
        intro s _
        have h1 : HasDerivAt (fun u => h - u) (-1) s := by
          simpa using (hasDerivAt_const s h).fun_sub (hasDerivAt_id s)
        have h2 := ((h1.fun_pow 2).div_const 2).neg.mul_const (ε / h)
        have hv : -(((2 : ℕ) : ℝ) * (h - s) ^ (2 - 1) * (-1) / 2) * (ε / h) = (h - s) * (ε / h) := by
          norm_num; ring
        rwa [hv] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
      ring
    rw [hcalc, ← hrem, Real.norm_eq_abs] at hint_le
    have hrem_bd : (h ^ 2 / 2) * (ε / h) = h * ε / 2 := by field_simp
    rw [hrem_bd] at hint_le
    have h2M : 2 * M ≤ h * ε / 2 := by
      have : h * ε = 4 * M + 1 := div_mul_cancel₀ _ hε.ne'
      linarith
    have hxt : |x t| ≤ M := hxM t (by linarith)
    have hxth : |x (t + h)| ≤ M := hxM (t + h) (by linarith)
    have hhv : h * |v t| ≤ h * ε := by
      have h1 : |h * v t| ≤ |x (t + h) - x t - h * v t| + |x (t + h)| + |x t| := by
        have eq1 : h * v t = -(x (t + h) - x t - h * v t) + (x (t + h) - x t) := by ring
        conv_lhs => rw [eq1]
        have t1 := abs_add_le (-(x (t + h) - x t - h * v t)) (x (t + h) - x t)
        rw [abs_neg] at t1
        have t2 := abs_sub (x (t + h)) (x t)
        linarith
      rw [abs_mul, abs_of_pos hh] at h1
      linarith
    exact le_of_mul_le_mul_left hhv hh
  exact ⟨hvt_le, hat_le⟩

/-! ### Section 4: Exact volume-preserving shear splitting `T_h` -/

/-- Coordinate shear on `ℝ³` adding `g(other coords)` to coordinate `i`. -/
def shear (i : Fin 3) (g : (Fin 2 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Function.update x i (x i + g (x ∘ i.succAbove))

/-- Every measurable coordinate shear on `ℝ³` preserves 3D Lebesgue measure. -/
lemma measurePreserving_shear (i : Fin 3) {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g) :
    MeasurePreserving (shear i g) (volume : Measure (Fin 3 → ℝ)) volume := by
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let T : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ) := fun p => (p.1 + g p.2, p.2)
  have hT_meas : Measurable T :=
    (measurable_fst.add (hg.comp measurable_snd)).prodMk measurable_snd
  have hT_mp : MeasurePreserving T (volume : Measure (ℝ × (Fin 2 → ℝ))) volume := by
    refine ⟨hT_meas, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply hT_meas hA, Measure.volume_eq_prod,
      Measure.prod_apply_symm (hT_meas hA), Measure.prod_apply_symm hA]
    refine lintegral_congr fun y => ?_
    have hpre : (fun t : ℝ => (t, y)) ⁻¹' (T ⁻¹' A) =
        (fun t : ℝ => t + g y) ⁻¹' ((fun t : ℝ => (t, y)) ⁻¹' A) := rfl
    rw [hpre]
    exact (measurePreserving_add_right (volume : Measure ℝ) (g y)).measure_preimage
      (measurable_prodMk_right hA).nullMeasurableSet
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hcomp : shear i g = e.symm ∘ T ∘ e := by
    ext x j
    simp only [Function.comp_apply, shear, e, T, MeasurableEquiv.piFinSuccAbove_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    refine Fin.succAboveCases i ?_ ?_ j
    · simp; congr 1
    · intro k; simp [Fin.succAbove_ne, Fin.removeNth]
  rw [hcomp]
  exact hmp.symm.comp (hT_mp.comp hmp)

/-- Symplectic-Euler / Lie–Trotter shear splitting step `T_h` for `(x, v, a)' = (v, a, -f(x))`. -/
def shearStep (h : ℝ) (f : ℝ → ℝ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  shear 2 (fun y => -h * f (y 0)) ∘
  shear 1 (fun y => h * y 1) ∘
  shear 0 (fun y => h * y 0)

lemma shearStep_apply (h : ℝ) (f : ℝ → ℝ) (x : Fin 3 → ℝ) :
    shearStep h f x = ![x 0 + h * x 1, x 1 + h * x 2, x 2 - h * f (x 0 + h * x 1)] := by
  ext j
  simp only [shearStep, Function.comp_apply, shear]
  match j with
  | 0 => simp [Fin.succAbove]
  | 1 => simp [Fin.succAbove]
  | 2 => simp [Fin.succAbove]; ring

lemma measurePreserving_shearStep (h : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    MeasurePreserving (shearStep h f) (volume : Measure (Fin 3 → ℝ)) volume := by
  have hm0 : Measurable (fun y : Fin 2 → ℝ => h * y 0) :=
    measurable_const.mul (measurable_pi_apply 0)
  have hm1 : Measurable (fun y : Fin 2 → ℝ => h * y 1) :=
    measurable_const.mul (measurable_pi_apply 1)
  have hm2 : Measurable (fun y : Fin 2 → ℝ => -h * f (y 0)) :=
    measurable_const.mul (hf.measurable.comp (measurable_pi_apply 0))
  exact (measurePreserving_shear 2 hm2).comp
    ((measurePreserving_shear 1 hm1).comp (measurePreserving_shear 0 hm0))

/-! ### Section 5: Discrete Grönwall error estimate for `(shearStep h f)^[N]` -/

lemma discrete_gronwall_shearStep {f x v a : ℝ → ℝ}
    (hf : Continuous f) (hsol : IsThirdOrderSol f x v a)
    {M C₀ C₁ L : ℝ} (_hM : 0 ≤ M) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hL : 0 ≤ L)
    (hxM : ∀ t ≥ 0, |x t| ≤ M)
    (hvC : ∀ t ≥ 0, |v t| ≤ C₁)
    (haC : ∀ t ≥ 0, |a t| ≤ C₁)
    (hfC₀ : ∀ s ∈ Icc (-M - 2) (M + 2), |f s| ≤ C₀)
    (hfL : ∀ s₁ ∈ Icc (-M - 2) (M + 2), ∀ s₂ ∈ Icc (-M - 2) (M + 2), |f s₁ - f s₂| ≤ L * |s₁ - s₂|)
    {k N : ℕ} (hk : 0 < k) (hN : 0 < N)
    {ε : ℝ} (_hε : 0 < ε)
    (hstep_small : ((k : ℝ) / N) * (C₁ + 1) ≤ 1)
    (hstep_le_one : ((k : ℝ) / N) ≤ 1)
    (herr_small :
      ((C₁ + C₀ + 2 * L * C₁ + 1) * ((k : ℝ) / N) / (2 * L + 1)) *
        Real.exp ((2 * L + 1) * k) < min ε 1) :
    ‖(shearStep ((k : ℝ) / N) f)^[N] ![x 0, v 0, a 0] - ![x k, v k, a k]‖ < ε := by
  let h : ℝ := (k : ℝ) / N
  have hh_pos : 0 < h := by positivity
  let A : ℝ := C₁ + C₀ + 2 * L * C₁ + 1
  let Λ : ℝ := 2 * L + 1
  have hA_pos : 0 < A := by positivity
  have hΛ_pos : 0 < Λ := by positivity
  let y : ℕ → Fin 3 → ℝ := fun j => (shearStep h f)^[j] ![x 0, v 0, a 0]
  let z : ℕ → Fin 3 → ℝ := fun j => ![x (j * h), v (j * h), a (j * h)]
  -- 1-step local truncation error: ‖shearStep h f (z j) - z (j + 1)‖ ≤ A * h ^ 2
  have hloc : ∀ j : ℕ, ‖shearStep h f (z j) - z (j + 1)‖ ≤ A * h ^ 2 := by
    intro j
    let t : ℝ := j * h
    have ht : 0 ≤ t := by positivity
    have htj1 : ((j + 1 : ℕ) : ℝ) * h = t + h := by push_cast; ring
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro idx
    rw [Pi.sub_apply, Real.norm_eq_abs, shearStep_apply]
    match idx with
    | 0 =>
      simp only [z, htj1, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hrem := taylor_rem_2 hsol ht hh_pos.le
      have hbound : ∀ s ∈ Ioc (0 : ℝ) h, ‖(h - s) * a (t + s)‖ ≤ (h - s) * C₁ := by
        intro s hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hs.2])]
        exact mul_le_mul_of_nonneg_left (haC (t + s) (by linarith [hs.1])) (by linarith [hs.2])
      have hcont : ContinuousOn (fun s => (h - s) * C₁) (uIcc 0 h) :=
        ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
      have hle := intervalIntegral.norm_integral_le_of_norm_le hh_pos.le
        (Eventually.of_forall hbound) (hcont.intervalIntegrable (μ := volume))
      have hcalc : ∫ s in (0 : ℝ)..h, (h - s) * C₁ = (h ^ 2 / 2) * C₁ := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) h,
            HasDerivAt (fun u => -((h - u) ^ 2 / 2) * C₁) ((h - s) * C₁) s := by
          intro s _
          have h1 : HasDerivAt (fun u => h - u) (-1) s := by
            simpa using (hasDerivAt_const s h).fun_sub (hasDerivAt_id s)
          have h2 := ((h1.fun_pow 2).div_const 2).neg.mul_const C₁
          have hv : -(((2 : ℕ) : ℝ) * (h - s) ^ (2 - 1) * (-1) / 2) * C₁ = (h - s) * C₁ := by
            norm_num; ring
          rwa [hv] at h2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
        ring
      rw [hcalc, ← hrem, Real.norm_eq_abs] at hle
      have hsym : |x t + h * v t - x (t + h)| = |x (t + h) - x t - h * v t| := by
        rw [← abs_neg]; congr 1; ring
      rw [hsym]
      have hC1_le : (h ^ 2 / 2) * C₁ ≤ A * h ^ 2 := by
        have : C₁ / 2 ≤ A := by simp only [A]; linarith [mul_nonneg (mul_nonneg zero_le_two hL) hC₁]
        nlinarith [sq_nonneg h]
      linarith
    | 1 =>
      simp only [z, htj1, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      let g : ℝ → ℝ := fun s => v (t + s) + (h - s) * a (t + s)
      have hg_deriv : ∀ s ∈ uIcc 0 h, HasDerivAt g ((h - s) * (-f (x (t + s)))) s := by
        intro s hs
        rw [uIcc_of_le hh_pos.le] at hs
        have hts : 0 ≤ t + s := by linarith [hs.1]
        have hd_shift : HasDerivAt (fun u : ℝ => t + u) 1 s := by
          simpa using (hasDerivAt_id s).const_add t
        have hdv : HasDerivAt (fun u => v (t + u)) (a (t + s)) s := by
          simpa [Function.comp_def] using (hsol.2.1 (t + s) hts).comp s hd_shift
        have hda : HasDerivAt (fun u => a (t + u)) (-f (x (t + s))) s := by
          simpa [Function.comp_def] using (hsol.2.2 (t + s) hts).comp s hd_shift
        have hdh : HasDerivAt (fun u => h - u) (-1) s := by
          simpa using (hasDerivAt_const s h).fun_sub (hasDerivAt_id s)
        have htot := hdv.fun_add (hdh.fun_mul hda)
        have hval : a (t + s) + ((-1) * a (t + s) + (h - s) * (-f (x (t + s)))) =
            (h - s) * (-f (x (t + s))) := by ring
        rwa [hval] at htot
      have hcont_g : ContinuousOn (fun s => (h - s) * (-f (x (t + s)))) (uIcc 0 h) := by
        rw [uIcc_of_le hh_pos.le]
        refine (continuous_const.sub continuous_id).continuousOn.mul ?_
        have hnf : Continuous (fun u => -f u) := continuous_neg.comp hf
        exact hnf.comp_continuousOn
          ((sol_continuousOn hsol).1.comp (continuous_const.add continuous_id).continuousOn
            fun s hs => by change 0 ≤ t + s; linarith [hs.1])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hcont_g.intervalIntegrable
      have hrem : v (t + h) - v t - h * a t = ∫ s in (0 : ℝ)..h, (h - s) * (-f (x (t + s))) := by
        rw [hftc]; simp only [g, sub_self, zero_mul, add_zero, sub_zero]; ring
      have hbound : ∀ s ∈ Ioc (0 : ℝ) h, ‖(h - s) * (-f (x (t + s)))‖ ≤ (h - s) * C₀ := by
        intro s hs
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by linarith [hs.2])]
        refine mul_le_mul_of_nonneg_left (hfC₀ _ ?_) (by linarith [hs.2])
        have hx := abs_le.mp (hxM (t + s) (by linarith [hs.1]))
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hcont : ContinuousOn (fun s => (h - s) * C₀) (uIcc 0 h) :=
        ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
      have hle := intervalIntegral.norm_integral_le_of_norm_le hh_pos.le
        (Eventually.of_forall hbound) (hcont.intervalIntegrable (μ := volume))
      have hcalc : ∫ s in (0 : ℝ)..h, (h - s) * C₀ = (h ^ 2 / 2) * C₀ := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) h,
            HasDerivAt (fun u => -((h - u) ^ 2 / 2) * C₀) ((h - s) * C₀) s := by
          intro s _
          have h1 : HasDerivAt (fun u => h - u) (-1) s := by
            simpa using (hasDerivAt_const s h).fun_sub (hasDerivAt_id s)
          have h2 := ((h1.fun_pow 2).div_const 2).neg.mul_const C₀
          have hv : -(((2 : ℕ) : ℝ) * (h - s) ^ (2 - 1) * (-1) / 2) * C₀ = (h - s) * C₀ := by
            norm_num; ring
          rwa [hv] at h2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
        ring
      rw [hcalc, ← hrem, Real.norm_eq_abs] at hle
      have hsym : |v t + h * a t - v (t + h)| = |v (t + h) - v t - h * a t| := by
        rw [← abs_neg]; congr 1; ring
      rw [hsym]
      have hC0_le : (h ^ 2 / 2) * C₀ ≤ A * h ^ 2 := by
        have : C₀ / 2 ≤ A := by simp only [A]; linarith [mul_nonneg (mul_nonneg zero_le_two hL) hC₁]
        nlinarith [sq_nonneg h]
      linarith
    | 2 =>
      simp only [z, htj1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hcont_a : ContinuousOn (fun s => -f (x (t + s))) (uIcc 0 h) := by
        rw [uIcc_of_le hh_pos.le]
        have hnf : Continuous (fun u => -f u) := continuous_neg.comp hf
        exact hnf.comp_continuousOn
          ((sol_continuousOn hsol).1.comp (continuous_const.add continuous_id).continuousOn
            fun s hs => by change 0 ≤ t + s; linarith [hs.1])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => a (t + s)) (f' := fun s => -f (x (t + s)))
        (fun s hs => by
          rw [uIcc_of_le hh_pos.le] at hs
          have hd_shift : HasDerivAt (fun u : ℝ => t + u) 1 s := by
            simpa using (hasDerivAt_id s).const_add t
          simpa [Function.comp_def] using (hsol.2.2 (t + s) (by linarith [hs.1])).comp s hd_shift)
        hcont_a.intervalIntegrable
      simp only [add_zero] at hftc
      have heq : a t - h * f (x t + h * v t) - a (t + h) =
          ∫ s in (0 : ℝ)..h, (f (x (t + s)) - f (x t + h * v t)) := by
        have h1 : a (t + h) - a t = - ∫ s in (0 : ℝ)..h, f (x (t + s)) := by
          rw [← hftc]; simp [intervalIntegral.integral_neg]
        have h2 : ∫ s in (0 : ℝ)..h, (f (x (t + s)) - f (x t + h * v t)) =
            (∫ s in (0 : ℝ)..h, f (x (t + s))) - h * f (x t + h * v t) := by
          have hcf : ContinuousOn (fun s => f (x (t + s))) (uIcc 0 h) := by
            rw [uIcc_of_le hh_pos.le]
            exact hf.comp_continuousOn
              ((sol_continuousOn hsol).1.comp (continuous_const.add continuous_id).continuousOn
                fun s hs => by change 0 ≤ t + s; linarith [hs.1])
          rw [intervalIntegral.integral_sub hcf.intervalIntegrable intervalIntegrable_const]
          simp
        linarith
      rw [heq]
      have hbound : ∀ s ∈ uIoc (0 : ℝ) h,
          ‖f (x (t + s)) - f (x t + h * v t)‖ ≤ 2 * L * C₁ * h := by
        intro s hs
        rw [uIoc_of_le hh_pos.le] at hs
        rw [Real.norm_eq_abs]
        have hxs_in : x (t + s) ∈ Icc (-M - 2) (M + 2) := by
          have hx := abs_le.mp (hxM (t + s) (by linarith [hs.1]))
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hxh_in : x t + h * v t ∈ Icc (-M - 2) (M + 2) := by
          have hx := abs_le.mp (hxM t ht)
          have hhv : |h * v t| ≤ 1 := by
            rw [abs_mul, abs_of_pos hh_pos]
            calc h * |v t| ≤ h * C₁ := mul_le_mul_of_nonneg_left (hvC t ht) hh_pos.le
              _ ≤ h * (C₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
              _ ≤ 1 := hstep_small
          have hhv' := abs_le.mp hhv
          exact ⟨by linarith [hx.1, hhv'.1], by linarith [hx.2, hhv'.2]⟩
        have hlip := hfL _ hxs_in _ hxh_in
        have hdx : |x (t + s) - x t| ≤ C₁ * h := by
          have hcont_v : ContinuousOn (fun u => v (t + u)) (uIcc 0 s) := by
            rw [uIcc_of_le hs.1.le]
            exact (sol_continuousOn hsol).2.1.comp (continuous_const.add continuous_id).continuousOn
              fun u hu => by change 0 ≤ t + u; linarith [hu.1]
          have hftc_x := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u => x (t + u)) (f' := fun u => v (t + u))
            (fun u hu => by
              rw [uIcc_of_le hs.1.le] at hu
              have hd_shift : HasDerivAt (fun r : ℝ => t + r) 1 u := by
                simpa using (hasDerivAt_id u).const_add t
              simpa [Function.comp_def] using (hsol.1 (t + u) (by linarith [hu.1])).comp u hd_shift)
            hcont_v.intervalIntegrable
          simp only [add_zero] at hftc_x
          rw [← hftc_x]
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := C₁)
            (a := 0) (b := s) fun u hu => by
              rw [uIoc_of_le hs.1.le] at hu
              rw [Real.norm_eq_abs]
              exact hvC (t + u) (by linarith [hu.1])
          rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs.1] at hle
          calc |∫ u in (0 : ℝ)..s, v (t + u)| ≤ C₁ * s := hle
            _ ≤ C₁ * h := mul_le_mul_of_nonneg_left hs.2 hC₁
        have hdiff_x : |x (t + s) - (x t + h * v t)| ≤ 2 * C₁ * h := by
          have h1 : x (t + s) - (x t + h * v t) = (x (t + s) - x t) - h * v t := by ring
          rw [h1]
          have t1 := abs_sub (x (t + s) - x t) (h * v t)
          have t2 : |h * v t| ≤ C₁ * h := by
            rw [abs_mul, abs_of_pos hh_pos, mul_comm]
            exact mul_le_mul_of_nonneg_right (hvC t ht) hh_pos.le
          linarith
        calc |f (x (t + s)) - f (x t + h * v t)|
            ≤ L * |x (t + s) - (x t + h * v t)| := hlip
          _ ≤ L * (2 * C₁ * h) := mul_le_mul_of_nonneg_left hdiff_x hL
          _ = 2 * L * C₁ * h := by ring
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh_pos] at hle
      have h2L : 2 * L * C₁ * h * h ≤ A * h ^ 2 := by
        have : 2 * L * C₁ ≤ A := by simp only [A]; linarith
        nlinarith [sq_nonneg h]
      linarith
  -- Induction on j ≤ N
  have hind : ∀ j : ℕ, j ≤ N → ‖y j - z j‖ ≤ (A * h / Λ) * ((1 + Λ * h) ^ j - 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hy0 : y 0 = z 0 := by simp [y, z]
      rw [hy0, sub_self, norm_zero]
      simp
    | succ j ih =>
      intro hjN
      have hj_le : j ≤ N := Nat.le_of_succ_le hjN
      have hprev := ih hj_le
      have hexp_j : (1 + Λ * h) ^ j ≤ Real.exp (Λ * k) := by
        calc (1 + Λ * h) ^ j
            ≤ (Real.exp (Λ * h)) ^ j := pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (Λ * h)]) j
          _ = Real.exp (j * (Λ * h)) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (Λ * k) := by
              refine Real.exp_le_exp.mpr ?_
              have hjk : (j : ℝ) * h ≤ (k : ℝ) := by
                have hjr : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj_le
                have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
                calc (j : ℝ) * ((k : ℝ) / N) ≤ (N : ℝ) * ((k : ℝ) / N) :=
                      mul_le_mul_of_nonneg_right hjr (by positivity)
                  _ = k := mul_div_cancel₀ _ hNpos.ne'
              nlinarith
      have hprev_lt1 : ‖y j - z j‖ < 1 := by
        have h1 : (A * h / Λ) * ((1 + Λ * h) ^ j - 1) ≤ (A * h / Λ) * Real.exp (Λ * k) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : (A * h / Λ) * Real.exp (Λ * k) < 1 := lt_of_lt_of_le herr_small (min_le_right _ _)
        linarith
      -- Lipschitz bound on shearStep h f between y j and z j
      have hlip_step : ‖shearStep h f (y j) - shearStep h f (z j)‖ ≤ (1 + Λ * h) * ‖y j - z j‖ := by
        have hy0_in : y j 0 + h * y j 1 ∈ Icc (-M - 2) (M + 2) := by
          have d0 : |y j 0 - z j 0| ≤ ‖y j - z j‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (y j - z j) 0
          have d1 : |y j 1 - z j 1| ≤ ‖y j - z j‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (y j - z j) 1
          have hz0 : |z j 0| ≤ M := by simpa [z] using hxM (j * h) (by positivity)
          have hz1 : |z j 1| ≤ C₁ := by simpa [z] using hvC (j * h) (by positivity)
          have hy0 : |y j 0| ≤ M + 1 := by
            have := abs_add_le (y j 0 - z j 0) (z j 0); simp at this; linarith
          have hy1 : |y j 1| ≤ C₁ + 1 := by
            have := abs_add_le (y j 1 - z j 1) (z j 1); simp at this; linarith
          have hhy1 : |h * y j 1| ≤ 1 := by
            rw [abs_mul, abs_of_pos hh_pos]
            exact le_trans (mul_le_mul_of_nonneg_left hy1 hh_pos.le) hstep_small
          have htot : |y j 0 + h * y j 1| ≤ M + 2 := by
            linarith [abs_add_le (y j 0) (h * y j 1)]
          exact ⟨by linarith [(abs_le.mp htot).1], by linarith [(abs_le.mp htot).2]⟩
        have hz0_in : z j 0 + h * z j 1 ∈ Icc (-M - 2) (M + 2) := by
          have hz0 : |z j 0| ≤ M := by simpa [z] using hxM (j * h) (by positivity)
          have hz1 : |z j 1| ≤ C₁ := by simpa [z] using hvC (j * h) (by positivity)
          have hhz1 : |h * z j 1| ≤ 1 := by
            rw [abs_mul, abs_of_pos hh_pos]
            exact le_trans (mul_le_mul_of_nonneg_left (by linarith : |z j 1| ≤ C₁ + 1) hh_pos.le)
              hstep_small
          have htot : |z j 0 + h * z j 1| ≤ M + 2 := by
            linarith [abs_add_le (z j 0) (h * z j 1)]
          exact ⟨by linarith [(abs_le.mp htot).1], by linarith [(abs_le.mp htot).2]⟩
        have d0 : |y j 0 - z j 0| ≤ ‖y j - z j‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (y j - z j) 0
        have d1 : |y j 1 - z j 1| ≤ ‖y j - z j‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (y j - z j) 1
        have d2 : |y j 2 - z j 2| ≤ ‖y j - z j‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (y j - z j) 2
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro idx
        rw [Pi.sub_apply, Real.norm_eq_abs, shearStep_apply, shearStep_apply]
        match idx with
        | 0 =>
          simp only [Matrix.cons_val_zero]
          have h1 : (y j 0 + h * y j 1) - (z j 0 + h * z j 1) =
              (y j 0 - z j 0) + h * (y j 1 - z j 1) := by ring
          rw [h1]
          have t1 := abs_add_le (y j 0 - z j 0) (h * (y j 1 - z j 1))
          rw [abs_mul, abs_of_pos hh_pos] at t1
          have hd1 : h * |y j 1 - z j 1| ≤ h * ‖y j - z j‖ :=
            mul_le_mul_of_nonneg_left d1 hh_pos.le
          have hle1 : (1 + h) * ‖y j - z j‖ ≤ (1 + Λ * h) * ‖y j - z j‖ := by
            have h1Λ : 1 ≤ Λ := by simp only [Λ]; linarith
            exact mul_le_mul_of_nonneg_right (by nlinarith [hh_pos]) (norm_nonneg _)
          linarith
        | 1 =>
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          have h1 : (y j 1 + h * y j 2) - (z j 1 + h * z j 2) =
              (y j 1 - z j 1) + h * (y j 2 - z j 2) := by ring
          rw [h1]
          have t1 := abs_add_le (y j 1 - z j 1) (h * (y j 2 - z j 2))
          rw [abs_mul, abs_of_pos hh_pos] at t1
          have hd2 : h * |y j 2 - z j 2| ≤ h * ‖y j - z j‖ :=
            mul_le_mul_of_nonneg_left d2 hh_pos.le
          have hle1 : (1 + h) * ‖y j - z j‖ ≤ (1 + Λ * h) * ‖y j - z j‖ := by
            have h1Λ : 1 ≤ Λ := by simp only [Λ]; linarith
            exact mul_le_mul_of_nonneg_right (by nlinarith [hh_pos]) (norm_nonneg _)
          linarith
        | 2 =>
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          have h1 : (y j 2 - h * f (y j 0 + h * y j 1)) -
              (z j 2 - h * f (z j 0 + h * z j 1)) =
              (y j 2 - z j 2) - h * (f (y j 0 + h * y j 1) - f (z j 0 + h * z j 1)) := by ring
          rw [h1]
          have t1 := abs_sub (y j 2 - z j 2) (h * (f (y j 0 + h * y j 1) - f (z j 0 + h * z j 1)))
          rw [abs_mul, abs_of_pos hh_pos] at t1
          have hf_diff : |f (y j 0 + h * y j 1) - f (z j 0 + h * z j 1)| ≤
              L * ((1 + h) * ‖y j - z j‖) := by
            have hlip := hfL _ hy0_in _ hz0_in
            have harg : |(y j 0 + h * y j 1) - (z j 0 + h * z j 1)| ≤ (1 + h) * ‖y j - z j‖ := by
              have eq1 : (y j 0 + h * y j 1) - (z j 0 + h * z j 1) =
                  (y j 0 - z j 0) + h * (y j 1 - z j 1) := by ring
              rw [eq1]
              have ta := abs_add_le (y j 0 - z j 0) (h * (y j 1 - z j 1))
              rw [abs_mul, abs_of_pos hh_pos] at ta
              have hd1 : h * |y j 1 - z j 1| ≤ h * ‖y j - z j‖ :=
                mul_le_mul_of_nonneg_left d1 hh_pos.le
              linarith
            exact le_trans hlip (mul_le_mul_of_nonneg_left harg hL)
          have hL1 : h * |f (y j 0 + h * y j 1) - f (z j 0 + h * z j 1)| ≤
              Λ * h * ‖y j - z j‖ := by
            have hh1 : h ≤ 1 := hstep_le_one
            have hLle : L * (1 + h) ≤ Λ := by simp only [Λ]; nlinarith
            calc h * |f (y j 0 + h * y j 1) - f (z j 0 + h * z j 1)|
                ≤ h * (L * ((1 + h) * ‖y j - z j‖)) :=
                  mul_le_mul_of_nonneg_left hf_diff hh_pos.le
              _ = h * (L * (1 + h)) * ‖y j - z j‖ := by ring
              _ ≤ h * Λ * ‖y j - z j‖ := by
                  have := mul_le_mul_of_nonneg_left hLle hh_pos.le
                  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
              _ = Λ * h * ‖y j - z j‖ := by ring
          linarith
      have hy_succ : y (j + 1) = shearStep h f (y j) := Function.iterate_succ_apply' _ j _
      rw [hy_succ]
      calc ‖shearStep h f (y j) - z (j + 1)‖
          = ‖(shearStep h f (y j) - shearStep h f (z j)) + (shearStep h f (z j) - z (j + 1))‖ := by
            congr 1; abel
        _ ≤ ‖shearStep h f (y j) - shearStep h f (z j)‖ + ‖shearStep h f (z j) - z (j + 1)‖ :=
            norm_add_le _ _
        _ ≤ (1 + Λ * h) * ‖y j - z j‖ + A * h ^ 2 := add_le_add hlip_step (hloc j)
        _ ≤ (1 + Λ * h) * ((A * h / Λ) * ((1 + Λ * h) ^ j - 1)) + A * h ^ 2 := by gcongr
        _ = (A * h / Λ) * ((1 + Λ * h) ^ (j + 1) - 1) := by
            have hΛne : Λ ≠ 0 := hΛ_pos.ne'
            field_simp
            ring
  have hfinal := hind N le_rfl
  have hNh : (N : ℝ) * h = k := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    exact mul_div_cancel₀ _ hNpos.ne'
  have hzN : z N = ![x k, v k, a k] := by simp [z, hNh]
  rw [← hzN]
  have hexpN : (1 + Λ * h) ^ N ≤ Real.exp (Λ * k) := by
    calc (1 + Λ * h) ^ N
        ≤ (Real.exp (Λ * h)) ^ N := pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (Λ * h)]) N
      _ = Real.exp (N * (Λ * h)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (Λ * k) := by congr 1; nlinarith [hNh]
  have h1 : (A * h / Λ) * ((1 + Λ * h) ^ N - 1) ≤ (A * h / Λ) * Real.exp (Λ * k) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (A * h / Λ) * Real.exp (Λ * k) < ε := lt_of_lt_of_le herr_small (min_le_left _ _)
  linarith

end MO475054

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475054.main) := by
  rintro ⟨f, hf_lip, hex, hbdd⟩
  have hf_cont : Continuous f := hf_lip.continuous
  -- Choose a global solution (x_p, v_p, a_p) for every initial point p ∈ ℝ³
  have hex_p : ∀ p : Fin 3 → ℝ, ∃ t : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ),
      t.1 0 = p 0 ∧ t.2.1 0 = p 1 ∧ t.2.2 0 = p 2 ∧ IsThirdOrderSol f t.1 t.2.1 t.2.2 := by
    intro p
    obtain ⟨x, v, a, hx, hv, ha, hsol⟩ := hex (p 0) (p 1) (p 2)
    exact ⟨(x, v, a), hx, hv, ha, hsol⟩
  choose sol hsol0 hsol1 hsol2 hsol using hex_p
  let xp : (Fin 3 → ℝ) → ℝ → ℝ := fun p => (sol p).1
  let vp : (Fin 3 → ℝ) → ℝ → ℝ := fun p => (sol p).2.1
  let ap : (Fin 3 → ℝ) → ℝ → ℝ := fun p => (sol p).2.2
  -- Unit cube Q₀ = [0, 1]³ has volume 1
  let Q₀ : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Icc (0 : ℝ) 1
  have hvol_Q₀ : (volume : Measure (Fin 3 → ℝ)) Q₀ = 1 := by
    change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) Q₀ = 1
    simp only [Q₀, Measure.pi_pi, Real.volume_Icc]
    norm_num
  -- Stratify Q₀ by uniform bound M : ℕ on |x_p(t)|
  let B : ℕ → Set (Fin 3 → ℝ) := fun M => {p ∈ Q₀ | ∀ t ≥ 0, |xp p t| ≤ (M : ℝ)}
  have hB_mono : Monotone B := fun M₁ M₂ hM p hp =>
    ⟨hp.1, fun t ht => le_trans (hp.2 t ht) (by exact_mod_cast hM)⟩
  have hB_union : (⋃ M : ℕ, B M) = Q₀ := by
    ext p
    simp only [mem_iUnion, B, mem_ofPred_eq]
    constructor
    · rintro ⟨_, hp, _⟩; exact hp
    · intro hp
      obtain ⟨M₀, hM₀⟩ := hbdd (xp p) (vp p) (ap p) (hsol p)
      obtain ⟨M, hM⟩ := exists_nat_ge M₀
      exact ⟨M, hp, fun t ht => le_trans (hM₀ t ht) hM⟩
  have hB_sup : ⨆ M : ℕ, (volume : Measure (Fin 3 → ℝ)) (B M) = 1 := by
    rw [← hB_mono.measure_iUnion, hB_union, hvol_Q₀]
  have hexM : ∃ M : ℕ, 0 < (volume : Measure (Fin 3 → ℝ)) (B M) := by
    by_contra h
    push Not at h
    have h0 : ∀ M, (volume : Measure (Fin 3 → ℝ)) (B M) = 0 := fun M => le_antisymm (h M) zero_le
    simp [h0] at hB_sup
  obtain ⟨M, hBM_pos⟩ := hexM
  have hBM_lt_top : (volume : Measure (Fin 3 → ℝ)) (B M) < ⊤ := by
    calc (volume : Measure (Fin 3 → ℝ)) (B M)
        ≤ (volume : Measure (Fin 3 → ℝ)) Q₀ := measure_mono fun _ hp => hp.1
      _ = 1 := hvol_Q₀
      _ < ⊤ := ENNReal.one_lt_top
  -- Choose ε ∈ (0, 1) with 32 * (M + 1) * ε² < vol(B M)
  let volBM : ℝ := ((volume : Measure (Fin 3 → ℝ)) (B M)).toReal
  have hvolBM_pos : 0 < volBM := ENNReal.toReal_pos hBM_pos.ne' hBM_lt_top.ne
  let ε : ℝ := min (1 / 2) (Real.sqrt (volBM / (64 * ((M : ℝ) + 1))))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_vol : ENNReal.ofReal (32 * ((M : ℝ) + 1) * ε ^ 2) <
      (volume : Measure (Fin 3 → ℝ)) (B M) := by
    have hsq : ε ^ 2 ≤ volBM / (64 * ((M : ℝ) + 1)) := by
      have h1 : ε ≤ Real.sqrt (volBM / (64 * ((M : ℝ) + 1))) := min_le_right _ _
      calc ε ^ 2 ≤ (Real.sqrt (volBM / (64 * ((M : ℝ) + 1)))) ^ 2 :=
            pow_le_pow_left₀ hε_pos.le h1 2
        _ = volBM / (64 * ((M : ℝ) + 1)) := Real.sq_sqrt (by positivity)
    have hreal : 32 * ((M : ℝ) + 1) * ε ^ 2 < volBM := by
      have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      calc 32 * ((M : ℝ) + 1) * ε ^ 2
          ≤ 32 * ((M : ℝ) + 1) * (volBM / (64 * ((M : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = volBM / 2 := by field_simp; ring
        _ < volBM := by linarith
    rw [← ENNReal.ofReal_toReal hBM_lt_top.ne]
    exact ENNReal.ofReal_lt_ofReal_iff hvolBM_pos |>.mpr hreal
  -- Stratify B M by time k : ℕ after which |v_p(t)| ≤ ε and |a_p(t)| ≤ ε
  let F : ℕ → Set (Fin 3 → ℝ) := fun k =>
    {p ∈ B M | ∀ t ≥ (k : ℝ), |vp p t| ≤ ε ∧ |ap p t| ≤ ε}
  have hF_mono : Monotone F := fun k₁ k₂ hk p hp =>
    ⟨hp.1, fun t ht => hp.2 t (le_trans (by exact_mod_cast hk) ht)⟩
  have hF_union : (⋃ k : ℕ, F k) = B M := by
    ext p
    simp only [mem_iUnion, F, mem_ofPred_eq]
    constructor
    · rintro ⟨_, hp, _⟩; exact hp
    · intro hp
      obtain ⟨T, _, hT⟩ := MO475054.tendsto_v_a_zero hf_cont (hsol p) (Nat.cast_nonneg M) hp.2 ε hε_pos
      obtain ⟨k, hk⟩ := exists_nat_ge T
      exact ⟨k, hp, fun t ht => hT t (le_trans hk ht)⟩
  have hF_sup : ⨆ k : ℕ, (volume : Measure (Fin 3 → ℝ)) (F k) =
      (volume : Measure (Fin 3 → ℝ)) (B M) := by
    rw [← hF_mono.measure_iUnion, hF_union]
  obtain ⟨k₀, hk₀⟩ := lt_iSup_iff.mp (hF_sup.symm ▸ hε_vol)
  let k : ℕ := max k₀ 1
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hFk_gt : ENNReal.ofReal (32 * ((M : ℝ) + 1) * ε ^ 2) <
      (volume : Measure (Fin 3 → ℝ)) (F k) :=
    lt_of_lt_of_le hk₀ (measure_mono (hF_mono (le_max_left _ _)))
  -- Uniform bounds on f, v_p, a_p over the box [-M - 2, M + 2]
  have hM2_nn : (0 : ℝ) ≤ (M : ℝ) + 2 := by positivity
  obtain ⟨C₀, hC₀_nn, hfC₀⟩ := MO475054.continuous_bound_Icc hf_cont (R := (M : ℝ) + 2)
  obtain ⟨L, hL_nn, hfL⟩ := MO475054.locallyLipschitz_lipschitzOn_Icc hf_lip hM2_nn
  have hfC₀' : ∀ s ∈ Icc (-(M : ℝ) - 2) ((M : ℝ) + 2), |f s| ≤ C₀ := fun s hs =>
    hfC₀ s ⟨by linarith [hs.1], hs.2⟩
  have hfL' : ∀ s₁ ∈ Icc (-(M : ℝ) - 2) ((M : ℝ) + 2), ∀ s₂ ∈ Icc (-(M : ℝ) - 2) ((M : ℝ) + 2),
      |f s₁ - f s₂| ≤ L * |s₁ - s₂| := fun s₁ h1 s₂ h2 =>
    hfL s₁ ⟨by linarith [h1.1], h1.2⟩ s₂ ⟨by linarith [h2.1], h2.2⟩
  let C₁ : ℝ := 4 * (M : ℝ) + 2 * C₀
  have hC₁_nn : 0 ≤ C₁ := by positivity
  -- Choose N large enough for discrete Grönwall at time k with tolerance ε
  let A : ℝ := C₁ + C₀ + 2 * L * C₁ + 1
  let Λ : ℝ := 2 * L + 1
  let Bnd : ℝ := max (max ((k : ℝ) * (C₁ + 1)) (k : ℝ))
    ((A * (k : ℝ) / Λ) * Real.exp (Λ * k) / min ε 1)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max Bnd 1)
  have hN_pos : 0 < N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    exact_mod_cast (by linarith : (0 : ℝ) < N)
  have hN_pos_r : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have hstep_small : ((k : ℝ) / N) * (C₁ + 1) ≤ 1 := by
    have h1 : (k : ℝ) * (C₁ + 1) < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN_gt
    rw [div_mul_eq_mul_div, div_le_one hN_pos_r]
    exact h1.le
  have hstep_le_one : ((k : ℝ) / N) ≤ 1 := by
    have h1 : (k : ℝ) < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN_gt
    exact (div_le_one hN_pos_r).mpr h1.le
  have herr_small : (A * ((k : ℝ) / N) / Λ) * Real.exp (Λ * k) < min ε 1 := by
    have hmin_pos : 0 < min ε 1 := lt_min hε_pos zero_lt_one
    have h1 : (A * (k : ℝ) / Λ) * Real.exp (Λ * k) / min ε 1 < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN_gt
    rw [div_lt_iff₀ hmin_pos] at h1
    have heq : (A * ((k : ℝ) / N) / Λ) * Real.exp (Λ * k) =
        ((A * (k : ℝ) / Λ) * Real.exp (Λ * k)) / N := by ring
    rw [heq, div_lt_iff₀ hN_pos_r]
    linarith
  -- Target thin box W = [-M - 1, M + 1] × [-2ε, 2ε] × [-2ε, 2ε]
  let W : Set (Fin 3 → ℝ) :=
    Set.univ.pi ![Icc (-(M : ℝ) - 1) ((M : ℝ) + 1), Icc (-2 * ε) (2 * ε), Icc (-2 * ε) (2 * ε)]
  have hW_meas : MeasurableSet W :=
    MeasurableSet.univ_pi fun j => by match j with | 0 => exact measurableSet_Icc | 1 => exact measurableSet_Icc | 2 => exact measurableSet_Icc
  have hW_vol : (volume : Measure (Fin 3 → ℝ)) W =
      ENNReal.ofReal (32 * ((M : ℝ) + 1) * ε ^ 2) := by
    change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) W = _
    simp only [W, Measure.pi_pi, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ ((M : ℝ) + 1) - (-(M : ℝ) - 1)),
      ← ENNReal.ofReal_mul (by nlinarith : 0 ≤ (((M : ℝ) + 1) - (-(M : ℝ) - 1)) * (2 * ε - -2 * ε))]
    congr 1; ring
  -- Every p ∈ F k maps under (shearStep (k/N) f)^[N] into W
  have hsub_W : F k ⊆ ((MO475054.shearStep ((k : ℝ) / N) f)^[N]) ⁻¹' W := by
    intro p hp
    have hxpM : ∀ t ≥ 0, |xp p t| ≤ (M : ℝ) := hp.1.2
    have hfpC₀ : ∀ t ≥ 0, |f (xp p t)| ≤ C₀ := fun t ht => by
      have hx := abs_le.mp (hxpM t ht)
      exact hfC₀' (xp p t) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hlk := MO475054.landau_kolmogorov hf_cont (hsol p) hC₀_nn hxpM hfpC₀
    have hgron := MO475054.discrete_gronwall_shearStep hf_cont (hsol p)
      (Nat.cast_nonneg M) hC₀_nn hC₁_nn hL_nn hxpM (fun t ht => (hlk t ht).1)
      (fun t ht => (hlk t ht).2) hfC₀' hfL' hk_pos hN_pos hε_pos hstep_small hstep_le_one herr_small
    have hp0_eq : ![xp p 0, vp p 0, ap p 0] = p := by
      ext j; match j with
      | 0 => exact hsol0 p
      | 1 => exact hsol1 p
      | 2 => exact hsol2 p
    rw [hp0_eq] at hgron
    have hvk_ak := hp.2 (k : ℝ) le_rfl
    have hxk := hxpM (k : ℝ) (Nat.cast_nonneg k)
    change ((MO475054.shearStep ((k : ℝ) / N) f)^[N] p) ∈ W
    intro j _
    have hdj : |((MO475054.shearStep ((k : ℝ) / N) f)^[N] p) j - (![xp p k, vp p k, ap p k] : Fin 3 → ℝ) j| < ε := by
      have := norm_le_pi_norm ((MO475054.shearStep ((k : ℝ) / N) f)^[N] p - ![xp p k, vp p k, ap p k]) j
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      linarith
    match j with
    | 0 =>
      simp only [Matrix.cons_val_zero] at hdj ⊢
      have h1 := abs_le.mp hdj.le
      have h2 := abs_le.mp hxk
      exact ⟨by linarith, by linarith⟩
    | 1 =>
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hdj ⊢
      have h1 := abs_le.mp hdj.le
      have h2 := abs_le.mp hvk_ak.1
      exact ⟨by linarith, by linarith⟩
    | 2 =>
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hdj ⊢
      have h1 := abs_le.mp hdj.le
      have h2 := abs_le.mp hvk_ak.2
      exact ⟨by linarith, by linarith⟩
  -- Measure preservation of (shearStep (k/N) f)^[N] yields vol(F k) ≤ vol(W) < vol(F k)
  have hmpN : MeasurePreserving ((MO475054.shearStep ((k : ℝ) / N) f)^[N])
      (volume : Measure (Fin 3 → ℝ)) volume :=
    (MO475054.measurePreserving_shearStep ((k : ℝ) / N) hf_cont).iterate N
  have hle_W : (volume : Measure (Fin 3 → ℝ)) (F k) ≤
      ENNReal.ofReal (32 * ((M : ℝ) + 1) * ε ^ 2) := by
    calc (volume : Measure (Fin 3 → ℝ)) (F k)
        ≤ (volume : Measure (Fin 3 → ℝ)) (((MO475054.shearStep ((k : ℝ) / N) f)^[N]) ⁻¹' W) :=
          measure_mono hsub_W
      _ = (volume : Measure (Fin 3 → ℝ)) W := hmpN.measure_preimage hW_meas.nullMeasurableSet
      _ = ENNReal.ofReal (32 * ((M : ℝ) + 1) * ε ^ 2) := hW_vol
  exact not_lt_of_ge hle_W hFk_gt
