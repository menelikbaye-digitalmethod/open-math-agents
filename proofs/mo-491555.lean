import OMAStatements.S_mo_491555

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable local instance (ν : Measure ℝ) : MeasurableSpace (Lp ℝ 2 ν) :=
  OMA.S_mo_491555.observationMeasurable ν

local instance (ν : Measure ℝ) : BorelSpace (Lp ℝ 2 ν) := ⟨rfl⟩

namespace OMA.Studentized491555

open OMA.S_mo_491555

private noncomputable def T : Set ℝ := Ioo 0 1

private noncomputable def trajectories (i : Fin 3) : ℝ → ℝ :=
  ![fun _ => 1, fun t => 1 + 2 * t, fun t => -(2 + 2 * t)] i

private noncomputable def law : Measure (Fin 3) :=
  (3 : ℝ≥0∞)⁻¹ • Measure.count

private instance : IsProbabilityMeasure law where
  measure_univ := by
    simp only [law, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finite,
      Set.finite_univ, Set.toFinite_toFinset, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def draws : Measure (Fin 2 → Fin 3) :=
  Measure.pi (fun _ => law)

private instance : IsProbabilityMeasure draws := by
  unfold draws
  infer_instance

private theorem trajectories_memLp (i : Fin 3) : MemLp (trajectories i) 2 (volume.restrict T) := by
  haveI : IsFiniteMeasure (volume.restrict T) :=
    ⟨by simp [T, Real.volume_Ioo]⟩
  have hmeas : Continuous (trajectories i) := by
    fin_cases i <;> simp [trajectories] <;> fun_prop
  refine MemLp.of_bound hmeas.aestronglyMeasurable 4 ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet T)] with t ht
  change 0 < t ∧ t < 1 at ht
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp [trajectories] <;> (try constructor) <;> linarith [ht.1, ht.2]

private noncomputable def vector (i : Fin 3) : Lp ℝ 2 (volume.restrict T) :=
  (trajectories_memLp i).toLp (trajectories i)

private theorem vector_zero_sum : vector 0 + vector 1 + vector 2 = 0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (vector 0 + vector 1) (vector 2),
    Lp.coeFn_add (vector 0) (vector 1), (trajectories_memLp 0).coeFn_toLp,
    (trajectories_memLp 1).coeFn_toLp, (trajectories_memLp 2).coeFn_toLp,
    Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (volume.restrict T)] with t h01 h12 h0 h1 h2 hzero
  simp only [Pi.add_apply, Pi.zero_apply] at h01 h12 hzero
  rw [h01, h12]
  change vector 0 t = trajectories 0 t at h0
  change vector 1 t = trajectories 1 t at h1
  change vector 2 t = trajectories 2 t at h2
  rw [h0, h1, h2, hzero]
  simp [trajectories]
  ring

private theorem sample_law (i : Fin 2) :
    IdentDistrib (fun ω : Fin 2 → Fin 3 => vector (ω i)) vector draws law := by
  have hmeas : Measurable vector := measurable_of_countable _
  refine ⟨(hmeas.comp (measurable_pi_apply i)).aemeasurable, hmeas.aemeasurable, ?_⟩
  change draws.map (vector ∘ Function.eval i) = law.map vector
  rw [← Measure.map_map hmeas (measurable_pi_apply i)]
  rw [show draws.map (Function.eval i) = law from
    (measurePreserving_eval (fun _ => law) i).map_eq]

private theorem integral_vector_zero : (∫ i, vector i ∂law) = 0 := by
  rw [law, integral_smul_measure, integral_count, Fin.sum_univ_three,
    vector_zero_sum, smul_zero]

private theorem integrable_vector : Integrable vector law := by
  refine memLp_one_iff_integrable.1 ?_
  have hs : AEStronglyMeasurable vector law :=
    (SimpleFunc.ofFinite vector).stronglyMeasurable.aestronglyMeasurable
  refine MemLp.of_bound hs (∑ i : Fin 3, ‖vector i‖) ?_
  exact Filter.Eventually.of_forall fun i =>
    Finset.single_le_sum (fun j _ => norm_nonneg (vector j)) (Finset.mem_univ i)

private def badDraw : Fin 2 → Fin 3 := ![0, 1]

private theorem badDraw_pos : draws {badDraw} ≠ 0 := by
  change (Measure.pi fun _ : Fin 2 => law) {badDraw} ≠ 0
  rw [Measure.pi_singleton, Fin.prod_univ_two]
  simp [law]

private theorem badDraw_formula (t : ℝ) (ht : 0 < t) :
    studentized (fun i => trajectories (badDraw i) t) = 1 + t⁻¹ := by
  have havg : sampleMean (fun i => trajectories (badDraw i) t) = 1 + t := by
    simp [sampleMean, Fin.sum_univ_two, badDraw, trajectories] <;> ring
  have hvar : sampleVariance (fun i => trajectories (badDraw i) t) = 2 * t ^ 2 := by
    unfold sampleVariance
    rw [havg]
    simp [Fin.sum_univ_two, badDraw, trajectories] <;> ring
  have hsqrt : Real.sqrt (2 * t ^ 2) = Real.sqrt 2 * t := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq ht.le]
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  simp only [studentized, Nat.cast_ofNat, havg, hvar, hsqrt]
  field_simp
  <;> ring

private theorem badDraw_not_memLp :
    ¬ MemLp (fun t => studentized (fun i => trajectories (badDraw i) t)) 2 (volume.restrict T) := by
  haveI : IsFiniteMeasure (volume.restrict T) :=
    ⟨by simp [T, Real.volume_Ioo]⟩
  intro hLp
  have heq : (fun t => 1 + t⁻¹) =ᵐ[volume.restrict T]
      (fun t => studentized (fun i => trajectories (badDraw i) t)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet T)] with t ht
    exact (badDraw_formula t ht.1).symm
  have hInt := memLp_one_iff_integrable.1 ((hLp.ae_eq heq.symm).mono_exponent (by norm_num))
  have hinv : IntegrableOn (fun t : ℝ => t⁻¹) T volume := by
    change Integrable (fun t : ℝ => t⁻¹) (volume.restrict T)
    have hdiff : ((fun t : ℝ => 1 + t⁻¹) - fun _ => 1) = fun t => t⁻¹ := by
      funext t
      change 1 + t⁻¹ - 1 = t⁻¹
      ring
    rw [← hdiff]
    exact hInt.sub (integrable_const 1)
  have hinterval : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hinv
  simp at hinterval

end OMA.Studentized491555

open OMA.S_mo_491555 OMA.Studentized491555

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491555.main) := by
  intro h
  have h' := h 2 (by norm_num) T measurableSet_Ioo (Fin 2 → Fin 3) draws
    (fun i ω => trajectories (ω i)) (fun i ω => trajectories_memLp (ω i))
  have hindep : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → Fin 3) => vector (ω i)) draws :=
    iIndepFun_pi (fun _ => (measurable_of_countable vector).aemeasurable)
  have hmem := h' hindep
    (fun i => (sample_law i).trans (sample_law 0).symm)
    (fun i => ⟨(sample_law i).integrable_iff.2 integrable_vector,
      (sample_law i).integral_eq.trans integral_vector_zero⟩)
  exact badDraw_not_memLp ((ae_iff_of_countable.1 hmem) badDraw badDraw_pos)
