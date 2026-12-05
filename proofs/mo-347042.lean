import OMAStatements.S_mo_347042
import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace OMA.P_mo_347042

open OMA.S_mo_347042

lemma dbar_norm_le (φ : ℂ → ℂ) (z : ℂ) : ‖dbar φ z‖ ≤ ‖fderiv ℝ φ z‖ := by
  unfold dbar
  set D := fderiv ℝ φ z
  have h1 : ‖D 1‖ ≤ ‖D‖ := by simpa using D.le_opNorm 1
  have h2 : ‖D Complex.I‖ ≤ ‖D‖ := by simpa using D.le_opNorm Complex.I
  rw [norm_div]
  have h2' : ‖(2:ℂ)‖ = 2 := by simp
  rw [h2', div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc ‖D 1 + Complex.I * D Complex.I‖ ≤ ‖D 1‖ + ‖Complex.I * D Complex.I‖ := norm_add_le _ _
    _ = ‖D 1‖ + ‖D Complex.I‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ ‖D‖ * 2 := by linarith

lemma dbar_eq_zero_of_eventuallyEq (φ : ℂ → ℂ) (z c : ℂ) (h : φ =ᶠ[𝓝 z] fun _ => c) :
    dbar φ z = 0 := by
  unfold dbar
  rw [h.fderiv_eq]
  simp

/-- A fixed bump function, equal to `1` on the closed unit disc and supported in the disc of
radius `2`. -/
noncomputable def g0 : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cut-off `φ_R(z) = g0(z / R)`. -/
noncomputable def phi (R : ℝ) (z : ℂ) : ℂ := ((g0 (R⁻¹ • z) : ℝ) : ℂ)

lemma phi_contDiff (R : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (phi R) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => g0 (R⁻¹ • z)) :=
    g0.contDiff.comp (contDiff_const_smul R⁻¹)
  exact Complex.ofRealCLM.contDiff.comp h1

lemma phi_eq_zero (R : ℝ) (hR : 0 < R) (z : ℂ) (hz : 2 * R ≤ ‖z‖) : phi R z = 0 := by
  have : g0 (R⁻¹ • z) = 0 := by
    by_contra hne
    have hmem : R⁻¹ • z ∈ Function.support (g0 : ℂ → ℝ) := hne
    rw [g0.support_eq] at hmem
    have hr : g0.rOut = 2 := rfl
    rw [hr, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hR, inv_mul_eq_div, div_lt_iff₀ hR] at hmem
    linarith
  unfold phi
  rw [this]
  simp

lemma phi_eq_one (R : ℝ) (hR : 0 < R) (z : ℂ) (hz : ‖z‖ ≤ R) : phi R z = 1 := by
  have : g0 (R⁻¹ • z) = 1 := by
    apply g0.one_of_mem_closedBall
    have hr : g0.rIn = 1 := rfl
    rw [hr, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hR, inv_mul_eq_div, div_le_one hR]
    exact hz
  unfold phi
  rw [this]
  simp

lemma phi_hasCompactSupport (R : ℝ) (hR : 0 < R) : HasCompactSupport (phi R) :=
  HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (2 * R)) (fun z hz => phi_eq_zero R hR z (by
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz; exact hz.le))

lemma dbar_phi_eq_zero (R : ℝ) (hR : 0 < R) (z : ℂ) (hz : ‖z‖ < R ∨ 2 * R < ‖z‖) :
    dbar (phi R) z = 0 := by
  rcases hz with hz | hz
  · apply dbar_eq_zero_of_eventuallyEq _ _ 1
    have hO : {w : ℂ | ‖w‖ < R} ∈ 𝓝 z := (isOpen_lt continuous_norm continuous_const).mem_nhds hz
    filter_upwards [hO] with w hw
    exact phi_eq_one R hR w (le_of_lt hw)
  · apply dbar_eq_zero_of_eventuallyEq _ _ 0
    have hO : {w : ℂ | 2 * R < ‖w‖} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hz
    filter_upwards [hO] with w hw
    exact phi_eq_zero R hR w (le_of_lt hw)

lemma fderiv_phi_norm_le (R : ℝ) (hR : 0 < R) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, ‖fderiv ℝ (g0 : ℂ → ℝ) x‖ ≤ M) (z : ℂ) :
    ‖fderiv ℝ (phi R) z‖ ≤ M * R⁻¹ := by
  have hg : HasFDerivAt (g0 : ℂ → ℝ) (fderiv ℝ g0 (R⁻¹ • z)) (R⁻¹ • z) :=
    ((g0.contDiff (n := 1)).differentiable one_ne_zero (R⁻¹ • z)).hasFDerivAt
  have hs : HasFDerivAt (fun w : ℂ => R⁻¹ • w) (R⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_smul R⁻¹
  have h := Complex.ofRealCLM.hasFDerivAt.comp z (hg.comp z hs)
  have hphi : phi R = Complex.ofRealCLM ∘ ((g0 : ℂ → ℝ) ∘ fun w : ℂ => R⁻¹ • w) := by
    funext w; simp [phi]
  rw [hphi, h.fderiv]
  have hB : ‖R⁻¹ • ContinuousLinearMap.id ℝ ℂ‖ ≤ R⁻¹ := by
    calc _ ≤ ‖R⁻¹‖ * ‖ContinuousLinearMap.id ℝ ℂ‖ := norm_smul_le _ _
      _ ≤ R⁻¹ * 1 := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_pos.2 hR).le
      _ = R⁻¹ := mul_one _
  have hA : ‖(fderiv ℝ (g0 : ℂ → ℝ) (R⁻¹ • z)).comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖
      ≤ M * R⁻¹ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hM _) hB (norm_nonneg _) hM0)
  calc _ ≤ ‖Complex.ofRealCLM‖ *
        ‖(fderiv ℝ (g0 : ℂ → ℝ) (R⁻¹ • z)).comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (M * R⁻¹) := by
      rw [Complex.ofRealCLM_norm]
      exact mul_le_mul_of_nonneg_left hA zero_le_one
    _ = M * R⁻¹ := one_mul _

lemma real_ineq (p q a R : ℝ) (hp0 : 0 < p) (hq : 1 / q = 1 - 1 / p) (ha0 : 0 ≤ a)
    (hap : a ≤ 1 - p / 2) (hR : 1 ≤ R) :
    R⁻¹ * (1 + 4 * R ^ 2) ^ (a / p) * ((2 * R) ^ 2) ^ (1 / q) ≤ 5 ^ (a / p) * 4 ^ (1 / q) := by
  have hR0 : 0 < R := by linarith
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hs0 : 0 ≤ a / p := div_nonneg ha0 hp0.le
  have h1 : (1 + 4 * R ^ 2) ^ (a / p) ≤ 5 ^ (a / p) * (R ^ 2) ^ (a / p) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hs0
  have h2 : ((2 * R) ^ 2) ^ (1 / q) = 4 ^ (1 / q) * (R ^ 2) ^ (1 / q) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  have hexp : a / p + 1 / q ≤ 1 / 2 := by
    rw [hq]
    have : a / p - 1 / p ≤ -1 / 2 := by
      rw [div_sub_div_same, div_le_iff₀ hp0]; linarith
    linarith
  have h3 : (R ^ 2) ^ (a / p) * (R ^ 2) ^ (1 / q) ≤ R := by
    rw [← Real.rpow_add (by positivity)]
    calc (R ^ 2) ^ (a / p + 1 / q) ≤ (R ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hR2 hexp
      _ = R := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hR0.le]
  have hRi : 0 ≤ R⁻¹ := inv_nonneg.2 hR0.le
  have h4 : 0 ≤ ((2 * R) ^ 2) ^ (1 / q) := Real.rpow_nonneg (by positivity) _
  calc R⁻¹ * (1 + 4 * R ^ 2) ^ (a / p) * ((2 * R) ^ 2) ^ (1 / q)
      ≤ R⁻¹ * (5 ^ (a / p) * (R ^ 2) ^ (a / p)) * ((2 * R) ^ 2) ^ (1 / q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hRi) h4
    _ = 5 ^ (a / p) * 4 ^ (1 / q) * (R⁻¹ * ((R ^ 2) ^ (a / p) * (R ^ 2) ^ (1 / q))) := by
        rw [h2]; ring
    _ ≤ 5 ^ (a / p) * 4 ^ (1 / q) * (R⁻¹ * R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hRi) (by positivity)
    _ = 5 ^ (a / p) * 4 ^ (1 / q) := by rw [inv_mul_cancel₀ hR0.ne', mul_one]

theorem solve (p : ℝ) (hp1 : 1 < p) (a : ℝ) (ha0 : 0 < a) (hap : a ≤ 1 - p / 2)
    (b : ℝ) (C : ℝ≥0) : ¬ HormanderLpEstimate p a b C := by
  intro H
  have hp0 : 0 < p := by linarith
  set B : Set ℂ := Metric.closedBall (0:ℂ) 1 with hBdef
  have hBm : MeasurableSet B := measurableSet_closedBall
  set f : ℂ → ℂ := B.indicator (fun _ => (1:ℂ)) with hfdef
  -- `f` is in `L^p_loc`
  have hfloc : LocLp p Set.univ f := by
    intro K hK _
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine MemLp.of_bound ((stronglyMeasurable_const.indicator hBm).aestronglyMeasurable) 1
      (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ B <;> simp [hfdef, hz]
  -- the weighted norm of `f` is finite
  have hfpt : ∀ z : ℂ, ‖f z‖ ^ p * (1 + ‖z‖ ^ 2) ^ b
      = B.indicator (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ b) z := by
    intro z
    by_cases hz : z ∈ B
    · simp [hfdef, hz]
    · simp [hfdef, hz, Real.zero_rpow hp0.ne']
  have hfint : wInt p b Set.univ f < ⊤ := by
    unfold wInt
    rw [Measure.restrict_univ]
    simp_rw [hfpt]
    have hcont : Continuous (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ b) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun z => Or.inl (show (1:ℝ) + ‖z‖ ^ 2 ≠ 0 by positivity))
    have hint : Integrable (B.indicator (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ b)) :=
      (integrable_indicator_iff hBm).2
        (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    exact hint.lintegral_lt_top
  obtain ⟨u, hu, hweak, hest⟩ := H Set.univ isOpen_univ isConnected_univ f hfloc hfint
  set h : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖u z‖ ^ p * (1 + ‖z‖ ^ 2) ^ (-a)) with hhdef
  have hhfin : ∫⁻ z, h z ≠ ⊤ := by
    have h1 := hest.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfint)
    have h2 : wInt p (-a) Set.univ u = ∫⁻ z, h z := by
      simp only [wInt, Measure.restrict_univ, hhdef]
    rw [h2] at h1
    exact h1.ne
  -- the tails of the weighted norm of `u` tend to zero
  set T : ℕ → ℝ≥0∞ := fun n => ∫⁻ z in {z : ℂ | (n:ℝ) ≤ ‖z‖}, h z with hTdef
  have hT : Tendsto T atTop (𝓝 0) := by
    have : IsFiniteMeasure (volume.withDensity h) := isFiniteMeasure_withDensity hhfin
    have hmeas : ∀ n : ℕ, MeasurableSet {z : ℂ | (n:ℝ) ≤ ‖z‖} :=
      fun n => measurableSet_le measurable_const measurable_norm
    have h1 := tendsto_measure_iInter_atTop (μ := volume.withDensity h)
      (s := fun n : ℕ => {z : ℂ | (n:ℝ) ≤ ‖z‖})
      (fun n => (hmeas n).nullMeasurableSet)
      (fun m n hmn z hz => by
        simp only [Set.mem_ofPred_eq] at hz ⊢; exact le_trans (Nat.cast_le.2 hmn) hz) ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ n : ℕ, {z : ℂ | (n:ℝ) ≤ ‖z‖}) = ∅ := by
      ext z
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_le]
      exact exists_nat_gt ‖z‖
    rw [hempty, measure_empty] at h1
    refine h1.congr (fun n => ?_)
    simp only [Function.comp, hTdef]
    exact withDensity_apply _ (hmeas n)
  -- constants
  obtain ⟨M0, hM0⟩ := ((g0.contDiff (n := 1)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (g0.hasCompactSupport.fderiv (𝕜 := ℝ))
  set M : ℝ := max M0 0 with hMdef
  have hM : ∀ x, ‖fderiv ℝ (g0 : ℂ → ℝ) x‖ ≤ M := fun x => (hM0 x).trans (le_max_left _ _)
  have hMnn : 0 ≤ M := le_max_right _ _
  set q : ℝ := Real.conjExponent p with hqdef
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 0 ≤ 1 / q := (one_div_pos.2 hq0).le
  have hqeq : 1 / q = 1 - 1 / p := by
    simp only [one_div]; exact hpq.one_sub_inv.symm
  set s : ℝ := a / p with hsdef
  have hs0 : 0 ≤ s := div_nonneg ha0.le hp0.le
  set V1 : ℝ≥0∞ := volume (Metric.closedBall (0:ℂ) 1) with hV1def
  have hV1 : V1 ≠ ⊤ := measure_closedBall_lt_top.ne
  set L : ℝ≥0∞ := ENNReal.ofReal (M * (5 ^ s * 4 ^ (1 / q))) * V1 ^ (1 / q) with hLdef
  have hL : L ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hq1 hV1)
  have hc0 : (∫ z, f z) ≠ 0 := by
    rw [hfdef, integral_indicator_const _ hBm]
    have hpos : 0 < volume.real B := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ one_pos).ne'
        measure_closedBall_lt_top.ne
    rw [Complex.real_smul, mul_one]
    exact_mod_cast hpos.ne'
  -- the key estimate
  have key : ∀ n : ℕ, 1 ≤ n → ‖∫ z, f z‖ₑ ≤ T n ^ (1 / p) * L := by
    intro n hn
    set R : ℝ := (n : ℝ) with hRdef
    have hR1 : 1 ≤ R := by rw [hRdef]; exact_mod_cast hn
    have hR0 : 0 < R := by linarith
    have htest : IsTestFunction Set.univ (phi R) :=
      ⟨phi_contDiff R, phi_hasCompactSupport R hR0, Set.subset_univ _⟩
    have hw := hweak (phi R) htest
    have hfphi : (fun z => f z * phi R z) = f := by
      funext z
      by_cases hz : z ∈ B
      · have hzR : ‖z‖ ≤ R := by
          have : ‖z‖ ≤ 1 := by simpa [hBdef] using hz
          linarith
        simp [hfdef, hz, phi_eq_one R hR0 z hzR]
      · simp [hfdef, hz]
    rw [hfphi] at hw
    have h1 : ‖∫ z, f z‖ₑ ≤ ∫⁻ z, ‖u z * dbar (phi R) z‖ₑ := by
      have : ‖∫ z, f z‖ₑ = ‖∫ z, u z * dbar (phi R) z‖ₑ := by rw [hw, enorm_neg]
      rw [this]; exact enorm_integral_le_lintegral_enorm _
    set S : Set ℂ := {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R} with hSdef
    have hSm : MeasurableSet S :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const)
    have hSc : IsCompact S :=
      (isCompact_closedBall (0:ℂ) (2 * R)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        (fun z hz => by simpa using hz.2)
    set G : ℝ := M * R⁻¹ * (1 + 4 * R ^ 2) ^ s with hGdef
    have hG0 : 0 ≤ G :=
      mul_nonneg (mul_nonneg hMnn (inv_nonneg.2 hR0.le)) (Real.rpow_nonneg (by positivity) _)
    have hpt : ∀ z, ‖u z * dbar (phi R) z‖ₑ ≤
        S.indicator (fun z => ENNReal.ofReal (‖u z‖ * (1 + ‖z‖ ^ 2) ^ (-s)) *
          ENNReal.ofReal G) z := by
      intro z
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz]
        have hX : 0 ≤ ‖u z‖ * (1 + ‖z‖ ^ 2) ^ (-s) := by positivity
        rw [← ENNReal.ofReal_mul hX, ← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        rw [norm_mul]
        have hd : ‖dbar (phi R) z‖ ≤ M * R⁻¹ :=
          (dbar_norm_le _ _).trans (fderiv_phi_norm_le R hR0 M hMnn hM z)
        have hwpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
        have hz1 : R ≤ ‖z‖ := hz.1
        have hz2 : ‖z‖ ≤ 2 * R := hz.2
        have hwle : 1 + ‖z‖ ^ 2 ≤ 1 + 4 * R ^ 2 := by nlinarith [norm_nonneg z]
        have hkey : 1 ≤ (1 + ‖z‖ ^ 2) ^ (-s) * (1 + 4 * R ^ 2) ^ s := by
          rw [Real.rpow_neg hwpos.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hwpos s)]
          exact Real.rpow_le_rpow hwpos.le hwle hs0
        have hUM : 0 ≤ ‖u z‖ * (M * R⁻¹) :=
          mul_nonneg (norm_nonneg _) (mul_nonneg hMnn (inv_nonneg.2 hR0.le))
        calc ‖u z‖ * ‖dbar (phi R) z‖ ≤ ‖u z‖ * (M * R⁻¹) :=
              mul_le_mul_of_nonneg_left hd (norm_nonneg _)
          _ = ‖u z‖ * (M * R⁻¹) * 1 := (mul_one _).symm
          _ ≤ ‖u z‖ * (M * R⁻¹) * ((1 + ‖z‖ ^ 2) ^ (-s) * (1 + 4 * R ^ 2) ^ s) :=
              mul_le_mul_of_nonneg_left hkey hUM
          _ = ‖u z‖ * (1 + ‖z‖ ^ 2) ^ (-s) * G := by rw [hGdef]; ring
      · have hz' : ¬ (R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R) := hz
        have h0 : dbar (phi R) z = 0 := by
          apply dbar_phi_eq_zero R hR0 z
          rw [not_and_or, not_le, not_le] at hz'
          exact hz'
        simp [h0]
    have hus : AEStronglyMeasurable u (volume.restrict S) :=
      (hu S hSc (Set.subset_univ _)).aestronglyMeasurable
    have hcs : Continuous (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ (-s)) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun z => Or.inl (show (1:ℝ) + ‖z‖ ^ 2 ≠ 0 by positivity))
    have hFm : AEMeasurable (fun z => ENNReal.ofReal (‖u z‖ * (1 + ‖z‖ ^ 2) ^ (-s)))
        (volume.restrict S) :=
      (hus.norm.aemeasurable.mul hcs.measurable.aemeasurable).ennreal_ofReal
    have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hpq hFm
      (aemeasurable_const (b := ENNReal.ofReal G))
    have hF1 : ∫⁻ z in S, (ENNReal.ofReal (‖u z‖ * (1 + ‖z‖ ^ 2) ^ (-s))) ^ p ≤ T n := by
      have heq : ∀ z, (ENNReal.ofReal (‖u z‖ * (1 + ‖z‖ ^ 2) ^ (-s))) ^ p = h z := by
        intro z
        have hwpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
        have hexp : -s * p = -a := by rw [hsdef]; field_simp
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
          Real.mul_rpow (norm_nonneg _) (by positivity), ← Real.rpow_mul hwpos.le, hexp]
      simp_rw [heq]
      exact lintegral_mono_set (fun z hz => hz.1)
    have hvolS : volume S ≤ ENNReal.ofReal ((2 * R) ^ 2) * V1 := by
      calc volume S ≤ volume (Metric.closedBall (0:ℂ) (2 * R)) :=
            measure_mono (fun z hz => by simpa using hz.2)
        _ = ENNReal.ofReal ((2 * R) ^ 2) * V1 := by
            rw [Measure.addHaar_closedBall' volume (0:ℂ) (by positivity),
              Complex.finrank_real_complex]
    have hreal : G * ((2 * R) ^ 2) ^ (1 / q) ≤ M * (5 ^ s * 4 ^ (1 / q)) := by
      have := real_ineq p q a R hp0 hqeq ha0.le hap hR1
      calc G * ((2 * R) ^ 2) ^ (1 / q)
          = M * (R⁻¹ * (1 + 4 * R ^ 2) ^ s * ((2 * R) ^ 2) ^ (1 / q)) := by rw [hGdef]; ring
        _ ≤ M * (5 ^ s * 4 ^ (1 / q)) := mul_le_mul_of_nonneg_left this hMnn
    have hG1 : (∫⁻ z in S, (ENNReal.ofReal G) ^ q) ^ (1 / q) ≤ L := by
      rw [setLIntegral_const]
      calc (ENNReal.ofReal G ^ q * volume S) ^ (1 / q)
          ≤ (ENNReal.ofReal G ^ q * (ENNReal.ofReal ((2 * R) ^ 2) * V1)) ^ (1 / q) := by
            gcongr
        _ = ENNReal.ofReal G * (ENNReal.ofReal ((2 * R) ^ 2) ^ (1 / q) * V1 ^ (1 / q)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq1, ENNReal.mul_rpow_of_nonneg _ _ hq1,
              ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
        _ = ENNReal.ofReal (G * ((2 * R) ^ 2) ^ (1 / q)) * V1 ^ (1 / q) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq1, ← mul_assoc,
              ← ENNReal.ofReal_mul hG0]
        _ ≤ L := by
            rw [hLdef]
            gcongr
    calc ‖∫ z, f z‖ₑ ≤ ∫⁻ z, ‖u z * dbar (phi R) z‖ₑ := h1
      _ ≤ ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (‖u z‖ * (1 + ‖z‖ ^ 2) ^ (-s)) *
            ENNReal.ofReal G) z := lintegral_mono hpt
      _ = ∫⁻ z in S, ENNReal.ofReal (‖u z‖ * (1 + ‖z‖ ^ 2) ^ (-s)) * ENNReal.ofReal G :=
            lintegral_indicator hSm _
      _ ≤ (∫⁻ z in S, (ENNReal.ofReal (‖u z‖ * (1 + ‖z‖ ^ 2) ^ (-s))) ^ p) ^ (1 / p) *
            (∫⁻ z in S, (ENNReal.ofReal G) ^ q) ^ (1 / q) := hHolder
      _ ≤ T n ^ (1 / p) * L := by
            gcongr
  have hlim : Tendsto (fun n : ℕ => T n ^ (1 / p) * L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => T n ^ (1 / p)) atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / p))) :=
      ((ENNReal.continuous_rpow_const).tendsto 0).comp hT
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)] at h1
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hL)
  have hle : ‖∫ z, f z‖ₑ ≤ 0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨1, key⟩)
  have hz : ‖∫ z, f z‖ₑ = 0 := nonpos_iff_eq_zero.1 hle
  exact hc0 (enorm_eq_zero.1 hz)

end OMA.P_mo_347042

open OMA.P_mo_347042 in
theorem OMA.solution : type_of% @OMA.S_mo_347042.main :=
  fun p hp1 _ a ha0 hap b C => solve p hp1 a ha0 hap b C
