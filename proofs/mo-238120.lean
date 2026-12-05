import OMAStatements.S_mo_238120
import Mathlib

/-!
Proof of mo-238120. For an `a`-measurable set `A`, write `Y = X + 1 ∈ [0, 2]` and use the layer cake
formula on `μ.restrict A` and on `μ`: the covariance `∫_A X - μ(A) E X` is the integral over
`t ∈ (0, 2]` of `μ(A ∩ {Y > t}) - μ(A) μ{Y > t}`, so it is at most `2α` in absolute value.
Splitting `E|d|` along the `a`-measurable set `{d ≥ 0}` gives `E|d| ≤ 4α`. Since `|d| ≤ 2`,
`exp((|d|/4)^2) - 1 ≤ 2 (|d|/4)^2 ≤ |d|/4`, which gives the second bound.
-/

open MeasureTheory

namespace OMA.P_mo_238120

theorem cov_bound {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (α : ℝ) (hX : Measurable X) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ 1)
    (A : Set Ω) (hA : MeasurableSet A)
    (hmix : ∀ B : Set Ω, MeasurableSet[MeasurableSpace.comap X inferInstance] B →
        |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ α) :
    |(∫ ω in A, X ω ∂μ) - μ.real A * ∫ ω, X ω ∂μ| ≤ 2 * α := by
  have hXi : Integrable X μ := by
    refine Integrable.of_bound hX.aestronglyMeasurable 1 ?_
    filter_upwards [hb] with ω h
    simpa [Real.norm_eq_abs] using h
  set Y : Ω → ℝ := fun ω => X ω + 1 with hY
  have hYi : Integrable Y μ := hXi.add (integrable_const 1)
  have hYnn : 0 ≤ᵐ[μ] Y := by
    filter_upwards [hb] with ω h
    have := (abs_le.1 h).1
    simp only [Pi.zero_apply, hY]; linarith
  have hYle : ∀ᵐ ω ∂μ, Y ω ≤ 2 := by
    filter_upwards [hb] with ω h
    have := (abs_le.1 h).2
    simp only [hY]; linarith
  have hBm : ∀ t : ℝ, MeasurableSet {ω | t < Y ω} := fun t =>
    measurableSet_lt measurable_const (hX.add_const 1)
  have hBc : ∀ t : ℝ, MeasurableSet[MeasurableSpace.comap X inferInstance] {ω | t < Y ω} := by
    intro t
    refine ⟨Set.Ioi (t - 1), measurableSet_Ioi, ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_setOf_eq, hY]
    constructor <;> intro h <;> linarith
  -- the sets {t < Y} are null for t ≥ 2
  have hnull : ∀ t : ℝ, 2 ≤ t → μ {ω | t < Y ω} = 0 := by
    intro t ht
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hYle] with ω h
    simp only [Set.mem_setOf_eq, not_lt]; linarith
  set G : ℝ → ℝ := fun t => (μ.restrict A).real {ω | t < Y ω} with hG
  set H : ℝ → ℝ := fun t => μ.real {ω | t < Y ω} with hH
  have hGeq : ∀ t, G t = μ.real (A ∩ {ω | t < Y ω}) := by
    intro t
    simp only [hG]
    rw [measureReal_restrict_apply (hBm t), Set.inter_comm]
  have hGanti : Antitone G := by
    intro s t hst
    simp only [hG]
    exact measureReal_mono (fun ω h => lt_of_le_of_lt hst h)
  have hHanti : Antitone H := by
    intro s t hst
    simp only [hH]
    exact measureReal_mono (fun ω h => lt_of_le_of_lt hst h)
  have hG0 : ∀ t ∈ Set.Ioi (0:ℝ) \ Set.Ioc 0 2, G t = 0 := by
    intro t ht
    have : 2 < t := by
      simp only [Set.mem_diff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at ht
      exact ht.2 ht.1
    simp only [hG, Measure.real]
    rw [Measure.restrict_apply (hBm t)]
    rw [measure_mono_null Set.inter_subset_left (hnull t this.le)]
    simp
  have hH0 : ∀ t ∈ Set.Ioi (0:ℝ) \ Set.Ioc 0 2, H t = 0 := by
    intro t ht
    have : 2 < t := by
      simp only [Set.mem_diff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at ht
      exact ht.2 ht.1
    simp only [hH, Measure.real]
    rw [hnull t this.le]
    simp
  have hLA : ∫ ω in A, Y ω ∂μ = ∫ t in Set.Ioc (0:ℝ) 2, G t := by
    rw [Integrable.integral_eq_integral_meas_lt hYi.integrableOn (ae_restrict_of_ae hYnn)]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self hG0
  have hL : ∫ ω, Y ω ∂μ = ∫ t in Set.Ioc (0:ℝ) 2, H t := by
    rw [Integrable.integral_eq_integral_meas_lt hYi hYnn]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self hH0
  have hGi : IntegrableOn G (Set.Ioc (0:ℝ) 2) :=
    ((hGanti.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hHi : IntegrableOn H (Set.Ioc (0:ℝ) 2) :=
    ((hHanti.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hshift : (∫ ω in A, X ω ∂μ) - μ.real A * ∫ ω, X ω ∂μ
      = (∫ ω in A, Y ω ∂μ) - μ.real A * ∫ ω, Y ω ∂μ := by
    simp only [hY]
    rw [integral_add hXi.integrableOn (integrable_const _), integral_add hXi (integrable_const _)]
    simp [measureReal_restrict_apply_univ]
    ring
  rw [hshift, hLA, hL, ← integral_const_mul, ← integral_sub hGi (hHi.const_mul _)]
  have hb2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc (0:ℝ) 2)
    (f := fun t => G t - μ.real A * H t) (C := α) (by simp) (by
      intro t _
      rw [Real.norm_eq_abs, hGeq]
      exact hmix _ (hBc t))
  rw [Real.norm_eq_abs] at hb2
  have : (volume : Measure ℝ).real (Set.Ioc (0:ℝ) 2) = 2 := by simp
  rw [this] at hb2
  linarith

end OMA.P_mo_238120

open OMA.P_mo_238120 in
theorem OMA.solution : type_of% @OMA.S_mo_238120.main := by
  intro Ω m μ _ a ha X α hX hb hmix
  intro d
  have hXi : Integrable X μ := by
    refine Integrable.of_bound hX.aestronglyMeasurable 1 ?_
    filter_upwards [hb] with ω h
    simpa [Real.norm_eq_abs] using h
  have hdi : Integrable d μ := integrable_condExp.sub (integrable_const _)
  have hdsm : StronglyMeasurable[a] d :=
    stronglyMeasurable_condExp.sub stronglyMeasurable_const
  -- covariance bound for a-measurable sets
  have hcov : ∀ A : Set Ω, MeasurableSet[a] A → |∫ ω in A, d ω ∂μ| ≤ 2 * α := by
    intro A hA
    have hAm : @MeasurableSet Ω m A := ha A hA
    have h1 : ∫ ω in A, d ω ∂μ = (∫ ω in A, X ω ∂μ) - μ.real A * ∫ ω, X ω ∂μ := by
      simp only [d]
      rw [integral_sub integrable_condExp.integrableOn (integrable_const _),
        setIntegral_condExp ha hXi hA]
      simp
    rw [h1]
    exact @cov_bound Ω m μ _ X α hX hb A hAm (fun B hB => hmix A B hA hB)
  set A : Set Ω := {ω | 0 ≤ d ω} with hAdef
  have hAa : MeasurableSet[a] A := hdsm.measurable measurableSet_Ici
  have hAm : @MeasurableSet Ω m A := ha A hAa
  have hAc : MeasurableSet[a] Aᶜ := hAa.compl
  have habs : ∫ ω, |d ω| ∂μ = (∫ ω in A, d ω ∂μ) - ∫ ω in Aᶜ, d ω ∂μ := by
    rw [← integral_add_compl hAm hdi.abs]
    rw [setIntegral_congr_fun hAm (fun ω hω => abs_of_nonneg (show 0 ≤ d ω from hω)),
      setIntegral_congr_fun hAm.compl (fun ω hω => abs_of_neg (show d ω < 0 from not_le.1 hω)),
      integral_neg]
    ring
  have hfirst : ∫ ω, |d ω| ∂μ ≤ 4 * α := by
    rw [habs]
    have e1 := abs_le.1 (hcov A hAa)
    have e2 := abs_le.1 (hcov Aᶜ hAc)
    linarith [e1.2, e2.1]
  refine ⟨hfirst, ?_⟩
  -- |d| ≤ 2 a.e.
  have hcb : ∀ᵐ ω ∂μ, |μ[X | a] ω| ≤ (1 : ℝ) := by
    apply ae_bdd_abs_condExp_of_ae_bdd_abs
    simpa using hb
  have hEX : |∫ u, X u ∂μ| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := 1) (f := X)
      (by filter_upwards [hb] with ω h; simpa [Real.norm_eq_abs] using h)
    simpa [Real.norm_eq_abs] using this
  have hd2 : ∀ᵐ ω ∂μ, |d ω| ≤ 2 := by
    filter_upwards [hcb] with ω h
    simp only [d]
    calc |μ[X | a] ω - ∫ u, X u ∂μ| ≤ |μ[X | a] ω| + |∫ u, X u ∂μ| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hpt : ∀ᵐ ω ∂μ, Real.exp ((|d ω| / 4) ^ 2) - 1 ≤ |d ω| / 4 := by
    filter_upwards [hd2] with ω h
    have h0 : 0 ≤ |d ω| := abs_nonneg _
    have hx : |(|d ω| / 4) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    have := abs_le.1 (Real.abs_exp_sub_one_le hx)
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (|d ω| / 4) ^ 2)] at this
    nlinarith [this.2]
  have hnn : 0 ≤ᵐ[μ] fun ω => Real.exp ((|d ω| / 4) ^ 2) - 1 := by
    filter_upwards with ω
    simp only [Pi.zero_apply, sub_nonneg]
    exact Real.one_le_exp (by positivity)
  calc (∫ ω, Real.exp ((|d ω| / 4) ^ 2) - 1 ∂μ) ≤ ∫ ω, |d ω| / 4 ∂μ :=
        integral_mono_of_nonneg hnn (hdi.abs.div_const 4) hpt
    _ = (∫ ω, |d ω| ∂μ) / 4 := integral_div _ _
    _ ≤ α := by linarith
