import OMAStatements.S_mo_413026

open MeasureTheory InformationTheory OMA.S_mo_413026
open scoped ENNReal NNReal

lemma oma_breg_pos (p q : ℝ≥0) (hq : q ≠ 0) :
    entropyBregman p q = (q : ℝ≥0∞) * ENNReal.ofReal (klFun ((p : ℝ) / q)) := by
  have hq' : (0 : ℝ) < q := by positivity
  rw [entropyBregman, if_neg hq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hq'.le]
  congr 1
  have hd : deriv entropyDensity q = Real.log q + 1 := by
    have := Real.deriv_mul_log (x := (q : ℝ)) hq'.ne'
    exact this
  rw [hd, entropyDensity, entropyDensity, klFun]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
    ring
  · have hp' : (0 : ℝ) < p := by positivity
    rw [Real.log_div hp'.ne' hq'.ne']
    field_simp
    ring

lemma oma_ac_iff {α : Type*} [MeasurableSpace α] (base : Measure α) (p q : α → ℝ≥0)
    (hp : Measurable p) (hq : Measurable q) :
    base.withDensity (fun x ↦ (p x : ℝ≥0∞)) ≪ base.withDensity (fun x ↦ (q x : ℝ≥0∞)) ↔
      base {x | q x = 0 ∧ p x ≠ 0} = 0 := by
  have hS : MeasurableSet {x | q x = 0 ∧ p x ≠ 0} :=
    (hq (measurableSet_singleton 0)).inter (hp (measurableSet_singleton 0)).compl
  constructor
  · intro h
    have h1 : base.withDensity (fun x ↦ (q x : ℝ≥0∞)) {x | q x = 0 ∧ p x ≠ 0} = 0 := by
      rw [withDensity_apply _ hS]
      apply setLIntegral_eq_zero hS
      intro x hx
      simp [hx.1]
    have h2 := h h1
    rw [withDensity_apply _ hS, lintegral_eq_zero_iff (by fun_prop)] at h2
    rw [Filter.EventuallyEq, ae_restrict_iff' hS] at h2
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h2] with x hx hxS
    exact hxS.2 (by simpa using hx hxS)
  · intro h
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
    rw [withDensity_apply _ hA, lintegral_eq_zero_iff (by fun_prop), Filter.EventuallyEq,
      ae_restrict_iff' hA] at hA0
    rw [withDensity_apply _ hA, lintegral_eq_zero_iff (by fun_prop), Filter.EventuallyEq,
      ae_restrict_iff' hA]
    rw [measure_eq_zero_iff_ae_notMem] at h
    filter_upwards [hA0, h] with x hx hxS hxA
    have := hx hxA
    simp only [Pi.zero_apply, ENNReal.coe_eq_zero] at this ⊢
    by_contra hne
    exact hxS ⟨this, hne⟩

theorem OMA.solution : type_of% @OMA.S_mo_413026.main := by
  intro α _ base p q hp hq hp1 hq1
  set μ := base.withDensity (fun x ↦ (p x : ℝ≥0∞)) with hμ
  set ν := base.withDensity (fun x ↦ (q x : ℝ≥0∞)) with hν
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity (by rw [hp1]; simp)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by rw [hq1]; simp)
  have hS : MeasurableSet {x | q x = 0 ∧ p x ≠ 0} :=
    (hq (measurableSet_singleton 0)).inter (hp (measurableSet_singleton 0)).compl
  by_cases hac : μ ≪ ν
  · have h0 := (oma_ac_iff base p q hp hq).1 hac
    rw [measure_eq_zero_iff_ae_notMem] at h0
    -- the Radon-Nikodym derivative
    set f : α → ℝ≥0∞ := fun x ↦ (p x : ℝ≥0∞) / (q x : ℝ≥0∞) with hf
    have hfm : Measurable f := by fun_prop
    have hrn : f =ᵐ[ν] μ.rnDeriv ν := by
      apply Measure.eq_rnDeriv hfm (Measure.MutuallySingular.zero_left)
      rw [zero_add, hν, ← withDensity_mul _ (by fun_prop) hfm]
      apply withDensity_congr_ae
      filter_upwards [h0] with x hx
      simp only [Pi.mul_apply, hf]
      rcases eq_or_ne (q x) 0 with h | h
      · have : p x = 0 := by
          by_contra hne
          exact hx ⟨h, hne⟩
        simp [h, this]
      · rw [ENNReal.mul_div_cancel (by simpa using h) (by simp)]
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    rw [lintegral_congr_ae (g := fun x ↦ ENNReal.ofReal (klFun (f x).toReal))]
    swap
    · filter_upwards [hrn] with x hx
      rw [hx]
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [h0] with x hx
    simp only [Pi.mul_apply, hf]
    rcases eq_or_ne (q x) 0 with h | h
    · have : p x = 0 := by
        by_contra hne
        exact hx ⟨h, hne⟩
      simp [h, this, entropyBregman]
    · rw [oma_breg_pos _ _ h, ENNReal.toReal_div]
      simp
  · rw [klDiv_of_not_ac hac]
    have h0 : base {x | q x = 0 ∧ p x ≠ 0} ≠ 0 := fun h => hac ((oma_ac_iff base p q hp hq).2 h)
    symm
    rw [eq_top_iff]
    calc ∞ = ∫⁻ x, Set.indicator {x | q x = 0 ∧ p x ≠ 0} (fun _ ↦ ∞) x ∂base := by
          rw [lintegral_indicator_const hS, ENNReal.top_mul h0]
      _ ≤ ∫⁻ x, entropyBregman (p x) (q x) ∂base := by
          apply lintegral_mono
          intro x
          by_cases hx : x ∈ {x | q x = 0 ∧ p x ≠ 0}
          · rw [Set.indicator_of_mem hx]
            simp [entropyBregman, hx.1, hx.2]
          · rw [Set.indicator_of_notMem hx]
            exact bot_le
