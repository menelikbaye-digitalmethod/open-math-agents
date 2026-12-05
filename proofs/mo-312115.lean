import OMAStatements.S_mo_312115

/-!
Proof of MathOverflow 312115 (mo-312115): the inequality
`∫∫ |u(y) - u(x)| ρ_δ(y - x) dx dy ≤ δ |u|_{BV}`.

Outline (the standard duality argument; no smooth approximation of `u` in BV is needed).
1. `dual_bound`: for `h ≠ 0` and `ψ ∈ C¹_c` with `|ψ| ≤ 1`, the field
   `Φ(x) = -(|h|⁻¹ ∫₀¹ ψ(x - t h) dt) h` is an admissible test field (`C¹`, compact support,
   `|Φ| ≤ 1`) with `div Φ(x) = |h|⁻¹ (ψ(x - h) - ψ(x))`. By translation invariance,
   `|h|⁻¹ ∫ (u(x + h) - u(x)) ψ(x) dx = ∫ u div Φ ≤ |u|_{BV}`.
2. `integral_abs_le`: if `f ∈ L¹` and `∫ f ψ ≤ C` for all such `ψ`, then `∫ |f| ≤ C`. Mollify the
   truncated sign of `f` with normed bump functions; the Lebesgue differentiation theorem
   (`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`) and dominated convergence
   pass to the limit.
3. `translation`: `∫ |u(x + h) - u(x)| dx ≤ |h| |u|_{BV}`.
4. `core`: substitute `y = x + z` (Tonelli plus translation invariance), use `|z| ≤ δ` on the support
   of `ρ_δ` and `∫ ρ_δ = 1`. `OMA.solution` first replaces `u` by a measurable representative.
-/

namespace OMA.P312115

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff ENNReal Convolution
open OMA.S_mo_312115

variable {n : ℕ}

/-- The line average `g(x) = ∫₀¹ ψ(x - t h) dt`. -/
noncomputable def lineAvg (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t in (0:ℝ)..1, ψ (x - t • h)

lemma continuous_line {F : Type*} [TopologicalSpace F] (ψ : EuclideanSpace ℝ (Fin n) → F)
    (hψ : Continuous ψ) (h y : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun t : ℝ => ψ (y - t • h)) := by fun_prop

lemma hasFDerivAt_lineAvg (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (h x₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (lineAvg ψ h) (∫ t in (0:ℝ)..1, fderiv ℝ ψ (x₀ - t • h)) x₀ := by
  have hcont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (hψc.fderiv ℝ)
  have hd : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  unfold lineAvg
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun x t => ψ (x - t • h)) (F' := fun x t => fderiv ℝ ψ (x - t • h)) (s := univ)
    (bound := fun _ => C) univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (fun x =>
      (continuous_line ψ hψ.continuous h x).aestronglyMeasurable)
  · exact (continuous_line ψ hψ.continuous h x₀).intervalIntegrable _ _
  · exact (continuous_line _ hcont h x₀).aestronglyMeasurable
  · exact Eventually.of_forall (fun t _ x _ => hC _)
  · exact intervalIntegrable_const
  · refine Eventually.of_forall (fun t _ x _ => ?_)
    have := (hd (x - t • h)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (t • h))
    simp only [ContinuousLinearMap.comp_id, id] at this
    exact this

lemma contDiff_lineAvg (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (h : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (lineAvg ψ h) := by
  have hcont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  rw [contDiff_one_iff_fderiv]
  have hD := hasFDerivAt_lineAvg ψ hψ hψc h
  refine ⟨fun x => (hD x).differentiableAt, ?_⟩
  have : fderiv ℝ (lineAvg ψ h) = fun x => ∫ t in (0:ℝ)..1, fderiv ℝ ψ (x - t • h) :=
    funext fun x => (hD x).fderiv
  rw [this]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t => fderiv ℝ ψ (x - t • h)) (by fun_prop) 0 1

lemma fderiv_lineAvg_apply (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (h x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (lineAvg ψ h) x h = ψ x - ψ (x - h) := by
  have hcont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  have hd : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  rw [(hasFDerivAt_lineAvg ψ hψ hψc h x).fderiv]
  rw [ContinuousLinearMap.intervalIntegral_apply (φ := fun t : ℝ => fderiv ℝ ψ (x - t • h))
    ((continuous_line _ hcont h x).intervalIntegrable _ _) h]
  have hderiv : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun t : ℝ => ψ (x - t • h)) (-(fderiv ℝ ψ (x - t • h) h)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => x - t • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub x
    have := (hd (x - t • h)).hasFDerivAt.comp_hasDerivAt t h1
    rw [map_neg] at this
    exact this
  have hint : IntervalIntegrable (fun t : ℝ => -(fderiv ℝ ψ (x - t • h) h)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    have := continuous_line _ hcont h x
    fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at this
  simp only [one_smul, zero_smul, sub_zero] at this
  linarith

lemma abs_lineAvg_le (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ1 : ∀ y, |ψ y| ≤ 1)
    (h x : EuclideanSpace ℝ (Fin n)) : |lineAvg ψ h x| ≤ 1 := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
    (f := fun t => ψ (x - t • h)) (fun t _ => by simpa [Real.norm_eq_abs] using hψ1 _)
  simpa [lineAvg, Real.norm_eq_abs] using this

lemma hasCompactSupport_lineAvg (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψc : HasCompactSupport ψ)
    (h : EuclideanSpace ℝ (Fin n)) : HasCompactSupport (lineAvg ψ h) := by
  set K := (fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.1 + p.2 • h) '' (tsupport ψ ×ˢ Icc (0:ℝ) 1)
  have hK : IsCompact K := (hψc.isCompact.prod isCompact_Icc).image (by fun_prop)
  refine HasCompactSupport.intro hK (fun x hx => ?_)
  unfold lineAvg
  have : ∀ t ∈ uIcc (0:ℝ) 1, ψ (x - t • h) = 0 := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hx ⟨(x - t • h, t), ⟨hmem, ht⟩, by simp⟩
  rw [intervalIntegral.integral_congr this]
  simp

/-- The divergence of a field `c(x) h` with a constant direction `h` is `Dc(x) h`. -/
lemma divergence_smul_const (c : EuclideanSpace ℝ (Fin n) → ℝ) (h x : EuclideanSpace ℝ (Fin n))
    (hc : DifferentiableAt ℝ c x) :
    divergence (fun y => c y • h) x = fderiv ℝ c x h := by
  unfold divergence
  rw [fderiv_smul_const hc]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr h]
  simp [map_sum, map_smul, mul_comm]


/-- `∫ u(x) c (ψ(x - h) - ψ(x)) dx = c ∫ (u(x + h) - u(x)) ψ(x) dx`. -/
lemma integral_div_eq (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : Integrable u)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψc : Continuous ψ) (hψ1 : ∀ x, |ψ x| ≤ 1)
    (h : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ∫ x, u x * (c * (ψ (x - h) - ψ x)) = c * ∫ x, (u (x + h) - u x) * ψ x := by
  have hb : ∀ y : EuclideanSpace ℝ (Fin n), ‖ψ y‖ ≤ 1 := fun y => by
    simpa [Real.norm_eq_abs] using hψ1 y
  have I1 : Integrable (fun x => u x * ψ (x - h)) :=
    hu.mul_bdd (by fun_prop : Continuous fun x => ψ (x - h)).aestronglyMeasurable
      (Eventually.of_forall fun x => hb _)
  have I2 : Integrable (fun x => u x * ψ x) :=
    hu.mul_bdd hψc.aestronglyMeasurable (Eventually.of_forall fun x => hb _)
  have I3 : Integrable (fun x => u (x + h) * ψ x) :=
    (hu.comp_add_right h).mul_bdd hψc.aestronglyMeasurable (Eventually.of_forall fun x => hb _)
  have e1 : ∫ x, u x * ψ (x - h) = ∫ x, u (x + h) * ψ x := by
    rw [← integral_add_right_eq_self (fun x => u x * ψ (x - h)) h]
    simp
  calc ∫ x, u x * (c * (ψ (x - h) - ψ x))
      = ∫ x, c * (u x * ψ (x - h) - u x * ψ x) := by congr 1; funext x; ring
    _ = c * ((∫ x, u x * ψ (x - h)) - ∫ x, u x * ψ x) := by
        rw [integral_const_mul, integral_sub I1 I2]
    _ = c * ∫ x, (u (x + h) - u x) * ψ x := by
        rw [e1]
        congr 1
        rw [← integral_sub I3 I2]
        congr 1; funext x; ring

/-- Duality step: `|h|⁻¹ ∫ (u(x + h) - u(x)) ψ(x) dx ≤ |u|_{BV}` for `ψ ∈ C¹_c`, `|ψ| ≤ 1`. -/
lemma dual_bound (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : Integrable u)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∀ x, |ψ x| ≤ 1) (h : EuclideanSpace ℝ (Fin n)) (hh : h ≠ 0) :
    ENNReal.ofReal (‖h‖⁻¹ * ∫ x, (u (x + h) - u x) * ψ x) ≤ bvSeminorm u := by
  set g := lineAvg ψ h with hg_def
  have hg : ContDiff ℝ 1 g := contDiff_lineAvg ψ hψ hψc h
  have hgc : HasCompactSupport g := hasCompactSupport_lineAvg ψ hψc h
  set c : EuclideanSpace ℝ (Fin n) → ℝ := fun x => -(‖h‖⁻¹ * g x) with hc_def
  have hc : ContDiff ℝ 1 c := (contDiff_const.mul hg).neg
  set Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => c x • h with hΦ_def
  have hΦ : ContDiff ℝ 1 Φ := hc.smul contDiff_const
  have hΦc : HasCompactSupport Φ := by
    refine hgc.mono (fun x hx => ?_)
    intro hgx
    apply hx
    simp [Φ, c, hgx]
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hΦ1 : ∀ x, ‖Φ x‖ ≤ 1 := by
    intro x
    have := abs_lineAvg_le ψ hψ1 h x
    have e : ‖Φ x‖ = |g x| := by
      simp only [Φ, c, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_inv, abs_norm]
      field_simp
    rw [e]
    exact this
  have hdiv : ∀ x, divergence Φ x = ‖h‖⁻¹ * (ψ (x - h) - ψ x) := by
    intro x
    have hcd : DifferentiableAt ℝ c x := (hc.differentiable one_ne_zero) x
    rw [divergence_smul_const c h x hcd]
    have hgd : DifferentiableAt ℝ g x := (hg.differentiable one_ne_zero) x
    have : fderiv ℝ c x = -(‖h‖⁻¹ • fderiv ℝ g x) := by
      have e : c = -(fun y => ‖h‖⁻¹ * g y) := by funext y; simp [c]
      rw [e, fderiv_neg, fderiv_const_mul hgd]
    rw [this]
    simp only [neg_apply, smul_apply, smul_eq_mul]
    rw [hg_def, fderiv_lineAvg_apply ψ hψ hψc h x]
    ring
  have hint : ∫ x, u x * divergence Φ x = ‖h‖⁻¹ * ∫ x, (u (x + h) - u x) * ψ x := by
    simp_rw [hdiv]
    exact integral_div_eq u hu ψ hψ.continuous hψ1 h _
  rw [← hint]
  unfold bvSeminorm
  exact le_iSup₂_of_le Φ ⟨hΦ, hΦc, hΦ1⟩ le_rfl


/-- If `∫ f ψ ≤ C` for every `ψ ∈ C¹_c` with `|ψ| ≤ 1`, then `∫ |f| ≤ C`. -/
lemma integral_abs_le (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Integrable f) (C : ℝ)
    (H : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∀ x, |ψ x| ≤ 1) → ∫ x, f x * ψ x ≤ C) :
    ∫ x, |f x| ≤ C := by
  set σ : ℝ → ℝ := fun a => if 0 ≤ a then 1 else -1 with hσ
  have hσm : Measurable σ := Measurable.ite measurableSet_Ici measurable_const measurable_const
  set s : EuclideanSpace ℝ (Fin n) → ℝ := fun x => σ (f x) with hs_def
  have hs : AEStronglyMeasurable s volume :=
    (hσm.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  have hfs : ∀ x, f x * s x = |f x| := by
    intro x
    simp only [s, σ]
    split_ifs with hx
    · rw [mul_one, abs_of_nonneg hx]
    · rw [mul_neg_one, abs_of_neg (not_le.mp hx)]
  have hs1 : ∀ x, |s x| ≤ 1 := by
    intro x; simp only [s, σ]; split_ifs <;> simp
  have step1 : ∀ R : ℝ,
      ∫ x, (closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun x => |f x|) x ≤ C := by
    intro R
    set sR := (closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator s with hsR_def
    have hsR_meas : AEStronglyMeasurable sR volume := hs.indicator measurableSet_closedBall
    have hsR1 : ∀ x, |sR x| ≤ 1 := by
      intro x
      by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R
      · simp only [sR, indicator_of_mem hx]; exact hs1 x
      · simp only [sR, indicator_of_notMem hx, abs_zero]; exact zero_le_one
    have hsR_cs : HasCompactSupport sR :=
      HasCompactSupport.intro (isCompact_closedBall 0 R) (fun x hx => indicator_of_notMem hx _)
    have hsR_int : Integrable sR volume := by
      rw [hsR_def, integrable_indicator_iff measurableSet_closedBall]
      exact Measure.integrableOn_of_bounded (M := 1) measure_closedBall_lt_top.ne hs
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hs1 x)
    have hsR_loc : LocallyIntegrable sR volume := hsR_int.locallyIntegrable
    let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun k =>
      ⟨1 / ((k : ℝ) + 1), 2 * (1 / ((k : ℝ) + 1)), by positivity, by
        have : (0:ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith⟩
    set ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun k => (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] sR with hψ_def
    have hψs : ∀ k, ContDiff ℝ 1 (ψ k) := fun k =>
      (φ k).hasCompactSupport_normed.contDiff_convolution_left _ (φ k).contDiff_normed hsR_loc
    have hψc : ∀ k, HasCompactSupport (ψ k) := fun k =>
      (φ k).hasCompactSupport_normed.convolution _ hsR_cs
    have hψ1 : ∀ k x, |ψ k x| ≤ 1 := by
      intro k x
      have := dist_convolution_le (μ := volume) (z₀ := (0:ℝ)) (ε := 1) (x₀ := x) zero_le_one
        (φ k).support_normed_eq.subset (φ k).nonneg_normed (φ k).integral_normed hsR_meas
        (fun y _ => by simpa [Real.dist_eq] using hsR1 y)
      simpa [Real.dist_eq] using this
    have hrOut : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      rw [mul_zero] at this
      exact this
    have hconv : ∀ᵐ x ∂volume, Tendsto (fun k => ψ k x) atTop (𝓝 (sR x)) :=
      ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hrOut
        (Eventually.of_forall fun k => le_rfl) hsR_loc
    have hlim : Tendsto (fun k => ∫ x, f x * ψ k x) atTop (𝓝 (∫ x, f x * sR x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |f x|) (fun k => ?_) hf.abs
        (fun k => ?_) ?_
      · exact hf.aestronglyMeasurable.mul (hψs k).continuous.aestronglyMeasurable
      · refine Eventually.of_forall fun x => ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |f x| * |ψ k x| ≤ |f x| * 1 := by gcongr; exact hψ1 k x
          _ = |f x| := mul_one _
      · filter_upwards [hconv] with x hx
        exact hx.const_mul (f x)
    have hle : ∫ x, f x * sR x ≤ C :=
      le_of_tendsto' hlim (fun k => H (ψ k) (hψs k) (hψc k) (hψ1 k))
    have heq : (fun x => f x * sR x) =
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun x => |f x|) := by
      funext x
      by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R
      · simp only [sR, indicator_of_mem hx, hfs]
      · simp only [sR, indicator_of_notMem hx, mul_zero]
    rw [heq] at hle
    exact hle
  have hlim2 : Tendsto (fun k : ℕ =>
      ∫ x, (closedBall (0 : EuclideanSpace ℝ (Fin n)) k).indicator (fun x => |f x|) x) atTop
      (𝓝 (∫ x, |f x|)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x|) (fun k => ?_) hf.abs
      (fun k => ?_) ?_
    · exact hf.abs.aestronglyMeasurable.indicator measurableSet_closedBall
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) k
      · rw [indicator_of_mem hx, abs_abs]
      · rw [indicator_of_notMem hx, abs_zero]; exact abs_nonneg _
    · refine Eventually.of_forall fun x => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with k hk
      have hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) k := by
        rw [mem_closedBall, dist_zero_right]
        exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
      rw [indicator_of_mem hx]
  exact le_of_tendsto' hlim2 (fun k => step1 k)


/-- The `L¹` translation estimate `∫ |u(x + h) - u(x)| dx ≤ |h| |u|_{BV}`. -/
lemma translation (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : Integrable u)
    (h : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ x, ‖u (x + h) - u x‖ₑ ≤ ‖h‖ₑ * bvSeminorm u := by
  by_cases hh : h = 0
  · subst hh; simp
  by_cases hbv : bvSeminorm u = ⊤
  · rw [hbv, ENNReal.mul_top (by simpa using hh)]; exact le_top
  set f := fun x => u (x + h) - u x with hf_def
  have hf : Integrable f := (hu.comp_add_right h).sub hu
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have key : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∀ x, |ψ x| ≤ 1) → ∫ x, f x * ψ x ≤ ‖h‖ * (bvSeminorm u).toReal := by
    intro ψ h1 h2 h3
    have := dual_bound u hu ψ h1 h2 h3 h hh
    rw [ENNReal.ofReal_le_iff_le_toReal hbv, inv_mul_le_iff₀ hpos] at this
    exact this
  have := integral_abs_le f hf _ key
  calc ∫⁻ x, ‖f x‖ₑ = ENNReal.ofReal (∫ x, ‖f x‖) :=
        (ofReal_integral_norm_eq_lintegral_enorm hf).symm
    _ ≤ ENNReal.ofReal (‖h‖ * (bvSeminorm u).toReal) :=
        ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using this)
    _ = ‖h‖ₑ * bvSeminorm u := by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ENNReal.ofReal_toReal hbv]

/-- The inequality for a measurable representative `u`. -/
lemma core (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : Integrable u) (hum : Measurable u)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (hρc : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρs : tsupport ρ ⊆ closedBall 0 1) (hρ1 : ∫ x, ρ x = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∫⁻ y, ∫⁻ x, ENNReal.ofReal (|u y - u x| * rhoDelta ρ δ (y - x)) ≤
      ENNReal.ofReal δ * bvSeminorm u := by
  set ρδ := rhoDelta ρ δ with hρδ_def
  have hρδc : Continuous ρδ := by
    have : ρδ = fun x => (δ ^ n)⁻¹ * ρ (δ⁻¹ • x) := rfl
    rw [this]
    fun_prop
  have hρδm : Measurable ρδ := hρδc.measurable
  have hρδ0 : ∀ x, 0 ≤ ρδ x := fun x =>
    mul_nonneg (inv_nonneg.mpr (pow_pos hδ n).le) (hρ0 _)
  have hρδs : ∀ z, ρδ z ≠ 0 → ‖z‖ ≤ δ := by
    intro z hz
    have h1 : ρ (δ⁻¹ • z) ≠ 0 := by
      intro h0
      apply hz
      show (δ ^ n)⁻¹ * ρ (δ⁻¹ • z) = 0
      rw [h0, mul_zero]
    have h2 : δ⁻¹ • z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      hρs (subset_tsupport _ h1)
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hδ] at h2
    rwa [inv_mul_le_iff₀ hδ, mul_one] at h2
  have hρδint : ∫ z, ρδ z = 1 := by
    show ∫ z, (δ ^ n)⁻¹ * ρ (δ⁻¹ • z) = 1
    rw [integral_const_mul, Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin, hρ1,
      smul_eq_mul, mul_one, abs_of_pos (pow_pos hδ n)]
    exact inv_mul_cancel₀ (pow_pos hδ n).ne'
  have hρδ1 : ∫⁻ z, ENNReal.ofReal (ρδ z) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hρδint)
      (Eventually.of_forall hρδ0), hρδint, ENNReal.ofReal_one]
  have hmeas1 : AEMeasurable (Function.uncurry fun y x =>
      ENNReal.ofReal (|u y - u x| * ρδ (y - x))) (volume.prod volume) := by
    apply Measurable.aemeasurable
    apply Measurable.ennreal_ofReal
    exact ((hum.comp measurable_fst).sub (hum.comp measurable_snd)).abs.mul
      (hρδm.comp (measurable_fst.sub measurable_snd))
  rw [lintegral_lintegral_swap hmeas1]
  have hshift : ∀ x, ∫⁻ y, ENNReal.ofReal (|u y - u x| * ρδ (y - x)) =
      ∫⁻ z, ENNReal.ofReal (|u (x + z) - u x| * ρδ z) := by
    intro x
    rw [← lintegral_add_left_eq_self _ x]
    simp only [add_sub_cancel_left]
  simp_rw [hshift]
  have hmeas2 : AEMeasurable (Function.uncurry fun x z =>
      ENNReal.ofReal (|u (x + z) - u x| * ρδ z)) (volume.prod volume) := by
    apply Measurable.aemeasurable
    apply Measurable.ennreal_ofReal
    exact ((hum.comp (measurable_fst.add measurable_snd)).sub (hum.comp measurable_fst)).abs.mul
      (hρδm.comp measurable_snd)
  rw [lintegral_lintegral_swap hmeas2]
  have hsplit : ∀ z, ∫⁻ x, ENNReal.ofReal (|u (x + z) - u x| * ρδ z) =
      ENNReal.ofReal (ρδ z) * ∫⁻ x, ‖u (x + z) - u x‖ₑ := by
    intro z
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext x
    rw [ENNReal.ofReal_mul (abs_nonneg _), Real.enorm_eq_ofReal_abs, mul_comm]
  simp_rw [hsplit]
  calc ∫⁻ z, ENNReal.ofReal (ρδ z) * ∫⁻ x, ‖u (x + z) - u x‖ₑ
      ≤ ∫⁻ z, ENNReal.ofReal (ρδ z) * (ENNReal.ofReal δ * bvSeminorm u) := by
        apply lintegral_mono
        intro z
        dsimp only
        by_cases hz : ρδ z = 0
        · simp [hz]
        · gcongr
          calc ∫⁻ x, ‖u (x + z) - u x‖ₑ ≤ ‖z‖ₑ * bvSeminorm u := translation u hu z
            _ ≤ ENNReal.ofReal δ * bvSeminorm u := by
                gcongr
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hρδs z hz)
    _ = (∫⁻ z, ENNReal.ofReal (ρδ z)) * (ENNReal.ofReal δ * bvSeminorm u) :=
        lintegral_mul_const _ hρδm.ennreal_ofReal
    _ = ENNReal.ofReal δ * bvSeminorm u := by rw [hρδ1, one_mul]

end OMA.P312115

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_312115.main := by
  intro n u hu _hbv ρ hρ hρ0 hρs hρ1 δ hδ
  set v := AEStronglyMeasurable.mk u hu.aestronglyMeasurable with hv_def
  have hv_sm : StronglyMeasurable v := hu.aestronglyMeasurable.stronglyMeasurable_mk
  have huv : u =ᵐ[volume] v := hu.aestronglyMeasurable.ae_eq_mk
  have hv : Integrable v := hu.congr huv
  have hbv_eq : OMA.S_mo_312115.bvSeminorm u = OMA.S_mo_312115.bvSeminorm v := by
    unfold OMA.S_mo_312115.bvSeminorm
    refine iSup_congr fun φ => iSup_congr fun _ => ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [huv] with x hx
    rw [hx]
  have hLHS : (∫⁻ y, ∫⁻ x,
      ENNReal.ofReal (|u y - u x| * OMA.S_mo_312115.rhoDelta ρ δ (y - x))) =
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (|v y - v x| * OMA.S_mo_312115.rhoDelta ρ δ (y - x)) := by
    have h1 : ∀ y, ∫⁻ x, ENNReal.ofReal (|u y - u x| * OMA.S_mo_312115.rhoDelta ρ δ (y - x)) =
        ∫⁻ x, ENNReal.ofReal (|u y - v x| * OMA.S_mo_312115.rhoDelta ρ δ (y - x)) := by
      intro y
      apply lintegral_congr_ae
      filter_upwards [huv] with x hx
      rw [hx]
    simp_rw [h1]
    apply lintegral_congr_ae
    filter_upwards [huv] with y hy
    rw [hy]
  rw [hLHS, hbv_eq]
  exact OMA.P312115.core v hv hv_sm.measurable ρ hρ.continuous hρ0 hρs hρ1 δ hδ
