import OMAStatements.S_mo_404759
import Mathlib

open OMA.S_mo_404759 MeasureTheory ProbabilityTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_404759.main := by
  intro Ω E F _ mE _ μ _ X Y f α hX hY hf _ hL2 hC hV
  rw [tendstoInMeasure_iff_measureReal_norm] at hC hV ⊢
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set η := δ * ε ^ 2 / 16 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (hC (ε / 2) (by positivity)) (δ / 3) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 (hV η hη) (δ / 3) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have a1 := hN1 n (le_of_max_le_left hn)
  have a2 := hN2 n (le_of_max_le_right hn)
  rw [Real.dist_eq, sub_zero, abs_lt] at a1 a2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let m := MeasurableSpace.comap (X n) mE
  have hm := (hX n).comap_le
  let Z := fun ω => f (X n ω, Y n ω)
  let C := μ[Z | m]
  let V := condVar m Z μ
  let A := {x | V x < η}
  have hAm : MeasurableSet[m] A := measurableSet_lt stronglyMeasurable_condExp.measurable measurable_const
  have hW : Integrable (fun x => (Z x - C x) ^ 2) μ := ((hL2 n).sub ((hL2 n).condExp (by norm_num))).integrable_sq
  have hint : ∫ x in A, V x ∂μ = ∫ x in A, (Z x - C x) ^ 2 ∂μ :=
    setIntegral_condExp hm (f := (Z - C) ^ 2) hW hAm
  have hle1 : ∫ x in A, V x ∂μ ≤ η := by
    have h1 : ∫ x in A, V x ∂μ ≤ ∫ x in A, η ∂μ :=
      setIntegral_mono_on integrable_condExp.integrableOn integrableOn_const (hm _ hAm) fun _ hx => hx.le
    rw [setIntegral_const, smul_eq_mul] at h1
    nlinarith [measureReal_le_one (μ := μ) (s := A)]
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ.restrict A)
    (Eventually.of_forall fun x => sq_nonneg (Z x - C x)) hW.restrict (ε ^ 2 / 4)
  have hB : μ.real ({x | ε / 2 ≤ ‖Z x - C x‖} ∩ A) ≤
      (μ.restrict A).real {x | ε ^ 2 / 4 ≤ (Z x - C x) ^ 2} :=
    (measureReal_mono (Set.inter_subset_inter_left A fun x hx => by
      rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hx
      show ε ^ 2 / 4 ≤ _
      nlinarith [sq_abs (Z x - C x)])).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_restrict_apply _ _))
  have hmid : μ.real ({x | ε / 2 ≤ ‖Z x - C x‖} ∩ A) ≤ δ / 4 := by
    nlinarith [hηdef, hint, hle1, hmk, mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ ε ^ 2 / 4), sq_pos_of_pos hε]
  have hcover : {x | ε ≤ ‖Z x - α‖} ⊆ {x | ε / 2 ≤ ‖C x - α‖} ∪
      {x | η ≤ ‖V x - 0‖} ∪ ({x | ε / 2 ≤ ‖Z x - C x‖} ∩ A) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, A, Real.norm_eq_abs, sub_zero] at hx ⊢
    by_cases h1 : ε / 2 ≤ |C x - α|
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : η ≤ |V x|
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨by linarith [abs_sub_le (Z x) (C x) α], lt_of_le_of_lt (le_abs_self _) (not_le.1 h2)⟩
  have hcov : μ.real {x | ε ≤ ‖Z x - α‖} ≤ μ.real {x | ε / 2 ≤ ‖C x - α‖} +
      μ.real {x | η ≤ ‖V x - 0‖} + μ.real ({x | ε / 2 ≤ ‖Z x - C x‖} ∩ A) :=
    (measureReal_mono hcover).trans <| (measureReal_union_le _ _).trans <|
      add_le_add (measureReal_union_le _ _) le_rfl
  have b1 : μ.real {x | ε / 2 ≤ ‖C x - α‖} < δ / 3 := a1.2
  have b2 : μ.real {x | η ≤ ‖V x - 0‖} < δ / 3 := a2.2
  linarith
