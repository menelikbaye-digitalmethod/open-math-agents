import OMAStatements.S_mo_506122

open MeasureTheory ComplexConjugate

open OMA.S_mo_506122 in
theorem OMA.solution : type_of% @OMA.S_mo_506122.main := by
  intro μ hμ a b ha hab
  set D := Metric.ball (0 : ℂ) 1 with hD
  have hDm : MeasurableSet D := measurableSet_ball
  have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  have hb : 0 < b := lt_of_lt_of_le ha ((hab 0 h0).1.trans (hab 0 h0).2)
  refine ⟨a / b, div_pos ha hb, fun h₁ hh => ⟨fun z => (a : ℂ) * h₁ z, ?_, ?_⟩⟩
  · exact (differentiableOn_const _).mul hh
  set g : ℂ → ℝ := fun z => ‖h₁ z‖ ^ 2 with hg
  have e1 : ∀ z, h₁ z * conj ((a : ℂ) * h₁ z) = ((a * g z : ℝ) : ℂ) := by
    intro z
    rw [map_mul, Complex.conj_ofReal, hg]
    simp only
    rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have e2 : ∀ z, ‖(a : ℂ) * h₁ z‖ ^ 2 / μ z = a ^ 2 * g z / μ z := by
    intro z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, hg]
    ring
  simp_rw [e1, e2]
  have hc0 : (∫ z in D, a * g z) = a * ∫ z in D, g z := integral_const_mul _ _
  rw [integral_complex_ofReal, Complex.ofReal_re]
  suffices hs : a / b * (∫ z in D, g z * μ z) + (∫ z in D, a ^ 2 * g z / μ z) ≤
      2 * ∫ z in D, a * g z by exact hs
  rw [hc0]
  have hgm : AEStronglyMeasurable g (Measure.restrict volume D) :=
    ((hh.continuousOn.norm).pow 2).aestronglyMeasurable hDm
  have hμm : AEStronglyMeasurable μ (Measure.restrict volume D) := hμ.aestronglyMeasurable
  have hgn : ∀ z, 0 ≤ g z := fun z => by positivity
  have hae : ∀ᵐ z ∂(Measure.restrict volume D), a ≤ μ z ∧ μ z ≤ b :=
    (ae_restrict_mem hDm).mono fun z hz => hab z hz
  have m1 : AEStronglyMeasurable (fun z => g z * μ z) (Measure.restrict volume D) := hgm.mul hμm
  have m2 : AEStronglyMeasurable (fun z => a ^ 2 * g z / μ z) (Measure.restrict volume D) :=
    ((hgm.const_mul (a ^ 2)).mul hμ.inv.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun z => by simp [div_eq_mul_inv])
  by_cases hi : Integrable g (Measure.restrict volume D)
  · have i1 : Integrable (fun z => g z * μ z) (Measure.restrict volume D) := by
      refine (hi.const_mul b).mono' m1 (hae.mono fun z hz => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hgn z) (ha.le.trans hz.1))]
      nlinarith [hgn z]
    have i2 : Integrable (fun z => a ^ 2 * g z / μ z) (Measure.restrict volume D) := by
      refine (hi.const_mul a).mono' m2 (hae.mono fun z hz => ?_)
      have hp : 0 < μ z := ha.trans_le hz.1
      have : a ^ 2 * g z / μ z ≤ a * g z := by
        rw [div_le_iff₀ hp]
        nlinarith [mul_nonneg (mul_nonneg ha.le (hgn z)) (sub_nonneg.mpr hz.1)]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) hp.le)]
      exact this
    have key : ∫ z in D, (a / b * (g z * μ z) + a ^ 2 * g z / μ z) ≤
        ∫ z in D, 2 * a * g z := by
      refine integral_mono_ae ((i1.const_mul _).add i2) (hi.const_mul _) (hae.mono fun z hz => ?_)
      have hp : 0 < μ z := ha.trans_le hz.1
      have t1 : a / b * (g z * μ z) ≤ a * g z := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hb]
        nlinarith [mul_nonneg (mul_nonneg ha.le (hgn z)) (sub_nonneg.mpr hz.2)]
      have t2 : a ^ 2 * g z / μ z ≤ a * g z := by
        rw [div_le_iff₀ hp]
        nlinarith [mul_nonneg (mul_nonneg ha.le (hgn z)) (sub_nonneg.mpr hz.1)]
      show a / b * (g z * μ z) + a ^ 2 * g z / μ z ≤ 2 * a * g z
      linarith
    have hc1 : (∫ z in D, a / b * (g z * μ z)) = a / b * ∫ z in D, g z * μ z :=
      integral_const_mul _ _
    have hc2 : (∫ z in D, 2 * a * g z) = 2 * a * ∫ z in D, g z := integral_const_mul _ _
    rw [integral_add (i1.const_mul _) i2, hc1, hc2] at key
    linarith
  · have n1 : ¬ Integrable (fun z => g z * μ z) (Measure.restrict volume D) := by
      intro h1
      refine hi ((h1.const_mul (1 / a)).mono' hgm (hae.mono fun z hz => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (hgn z)]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ ha]
      nlinarith [mul_nonneg (hgn z) (sub_nonneg.mpr hz.1)]
    have n2 : ¬ Integrable (fun z => a ^ 2 * g z / μ z) (Measure.restrict volume D) := by
      intro h2
      refine hi ((h2.const_mul (b / a ^ 2)).mono' hgm (hae.mono fun z hz => ?_))
      have hp : 0 < μ z := ha.trans_le hz.1
      rw [Real.norm_eq_abs, abs_of_nonneg (hgn z)]
      rw [show b / a ^ 2 * (a ^ 2 * g z / μ z) = b * g z / μ z by field_simp]
      rw [le_div_iff₀ hp]
      nlinarith [mul_nonneg (hgn z) (sub_nonneg.mpr hz.2)]
    rw [integral_undef n1, integral_undef n2, integral_undef hi]
    simp
