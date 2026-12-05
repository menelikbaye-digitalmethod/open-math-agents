import OMAStatements.S_mo_361034
import Mathlib

namespace MO361034

open MeasureTheory ProbabilityTheory

abbrev Ω := ℕ → ℝ

noncomputable def ν : Measure ℝ := gaussianReal 0 1

noncomputable def P : Measure Ω := Measure.infinitePi (fun _ : ℕ => ν)

instance : IsProbabilityMeasure ν := by unfold ν; infer_instance
instance : IsProbabilityMeasure P := by unfold P; infer_instance

def ξ (n : ℕ) (ω : Ω) : ℝ := ω n

noncomputable def p (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

def η (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range n, ξ i ω ^ 2

noncomputable def ζ (t : ℝ) (ω : Ω) : ℝ :=
  η ⌊t⌋₊ ω * (t - ⌊t⌋₊) * (η (⌊t⌋₊ + 1) ω * (⌊t⌋₊ + 1 - t))

lemma hξ (n : ℕ) : Measurable (ξ n) := measurable_pi_apply n

lemma hind : iIndepFun ξ P :=
  iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => id) (fun _ => measurable_id)

lemma hmapν (n : ℕ) : P.map (ξ n) = ν := Measure.infinitePi_map_eval _ n

lemma hmap (n : ℕ) : P.map (ξ n) = volume.withDensity (fun x => ENNReal.ofReal (p x)) := by
  rw [hmapν, ν, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rfl

lemma hpos (x : ℝ) : 0 < p x := gaussianPDFReal_pos 0 1 x one_ne_zero

lemma hp : Measurable p := by
  unfold p
  first
  | exact measurable_gaussianPDFReal 0 1
  | fun_prop

lemma ν_pos (S : Set ℝ) (hS : volume S ≠ 0) : ν S ≠ 0 := by
  intro h
  apply hS
  have hac : volume ≪ ν := by
    rw [ν, gaussianReal_of_var_ne_zero 0 one_ne_zero]
    apply withDensity_absolutelyContinuous'
    · exact (measurable_gaussianPDF 0 1).aemeasurable
    · exact Filter.Eventually.of_forall fun x => (gaussianPDF_pos 0 one_ne_zero x).ne'
  exact hac h

lemma Pξ (n : ℕ) (S : Set ℝ) (hS : MeasurableSet S) : P (ξ n ⁻¹' S) = ν S := by
  rw [← Measure.map_apply (hξ n) hS, hmapν]

lemma meas_η (n : ℕ) : Measurable (η n) := by
  unfold η
  exact Finset.measurable_sum _ fun i _ => (hξ i).pow_const 2

lemma meas_ζ (t : ℝ) : Measurable (ζ t) := by
  unfold ζ
  exact ((meas_η _).mul_const _).mul ((meas_η _).mul_const _)

lemma η_nonneg (n : ℕ) (ω : Ω) : 0 ≤ η n ω :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

lemma ζ2 : ζ 2 = fun _ => 0 := by
  funext ω
  unfold ζ
  rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
  push_cast
  ring

lemma ζ32 (ω : Ω) : ζ (3 / 2) ω = η 1 ω * η 2 ω / 4 := by
  unfold ζ
  rw [show ⌊(3 / 2 : ℝ)⌋₊ = 1 by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num]
  push_cast
  ring

lemma ζ52 (ω : Ω) : ζ (5 / 2) ω = η 2 ω * η 3 ω / 4 := by
  unfold ζ
  rw [show ⌊(5 / 2 : ℝ)⌋₊ = 2 by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num]
  push_cast
  ring

lemma η_le (ω : Ω) : η 1 ω ≤ η 3 ω := by
  unfold η
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  nlinarith [sq_nonneg (ξ 1 ω), sq_nonneg (ξ 2 ω)]

lemma disjointAB : ζ (5 / 2) ⁻¹' Set.Iio 4 ∩ ζ (3 / 2) ⁻¹' Set.Ici 4 = ∅ := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Ici,
    Set.mem_empty_iff_false, iff_false, not_and, not_le]
  intro h
  rw [ζ52] at h
  rw [ζ32]
  have := η_le ω
  have := η_nonneg 2 ω
  nlinarith

lemma B_pos : P (ζ (3 / 2) ⁻¹' Set.Ici 4) ≠ 0 := by
  have hsub : ξ 0 ⁻¹' Set.Ici 2 ⊆ ζ (3 / 2) ⁻¹' Set.Ici 4 := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_Ici] at hω ⊢
    rw [ζ32]
    unfold η
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h1 : 4 ≤ ξ 0 ω ^ 2 := by nlinarith
    nlinarith [sq_nonneg (ξ 1 ω)]
  intro h
  have := measure_mono_null hsub h
  rw [Pξ 0 _ measurableSet_Ici] at this
  apply ν_pos (Set.Icc 2 3) _ (measure_mono_null Set.Icc_subset_Ici_self this)
  rw [Real.volume_Icc]; norm_num

lemma A_pos : P (ζ (5 / 2) ⁻¹' Set.Iio 4) ≠ 0 := by
  have hsub : (⋂ i ∈ Finset.range 3, ξ i ⁻¹' Set.Ioo (-1 / 2) (1 / 2)) ⊆
      ζ (5 / 2) ⁻¹' Set.Iio 4 := by
    intro ω hω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo, Finset.mem_range] at hω
    simp only [Set.mem_preimage, Set.mem_Iio]
    rw [ζ52]
    unfold η
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 := hω 0 (by norm_num)
    have h1 := hω 1 (by norm_num)
    have h2 := hω 2 (by norm_num)
    have a0 : ξ 0 ω ^ 2 < 1 := by nlinarith [h0.1, h0.2]
    have a1 : ξ 1 ω ^ 2 < 1 := by nlinarith [h1.1, h1.2]
    have a2 : ξ 2 ω ^ 2 < 1 := by nlinarith [h2.1, h2.2]
    have b0 := sq_nonneg (ξ 0 ω)
    have b1 := sq_nonneg (ξ 1 ω)
    have b2 := sq_nonneg (ξ 2 ω)
    nlinarith [mul_nonneg (add_nonneg b0 b1) (add_nonneg (add_nonneg b0 b1) b2)]
  intro h
  have h0 := measure_mono_null hsub h
  rw [hind.measure_inter_preimage_eq_mul (Finset.range 3) (fun _ _ => measurableSet_Ioo)] at h0
  rw [Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, -, hi⟩ := h0
  rw [Pξ i _ measurableSet_Ioo] at hi
  apply ν_pos _ _ hi
  rw [Real.volume_Ioo]; norm_num

noncomputable def F : MeasurableSpace Ω :=
  ⨆ r ∈ Set.Icc (0 : ℝ) 2, MeasurableSpace.comap (ζ r) (inferInstance : MeasurableSpace ℝ)

theorem disproof : ¬ (type_of% @OMA.S_mo_361034.main) := by
  intro h
  have H : P[(ζ (5 / 2) ⁻¹' Set.Iio 4).indicator (1 : Ω → ℝ) | F]
      =ᵐ[P] P[(ζ (5 / 2) ⁻¹' Set.Iio 4).indicator (1 : Ω → ℝ) | MeasurableSpace.comap (ζ 2) inferInstance] :=
    h Ω P ξ p hξ hind hp hpos hmap 2 (5 / 2) (by norm_num) (by norm_num) (Set.Iio 4)
      measurableSet_Iio
  set A := ζ (5 / 2) ⁻¹' Set.Iio 4 with hA
  set B := ζ (3 / 2) ⁻¹' Set.Ici 4 with hB
  have hAm : MeasurableSet A := meas_ζ _ measurableSet_Iio
  have hBm : MeasurableSet B := meas_ζ _ measurableSet_Ici
  rw [ζ2, MeasurableSpace.comap_const, condExp_bot', integral_indicator_one hAm] at H
  rw [show P.real Set.univ = 1 by simp [measureReal_def]] at H
  simp only [inv_one, one_smul] at H
  have hF : F ≤ (inferInstance : MeasurableSpace Ω) :=
    iSup₂_le fun r _ => (meas_ζ r).comap_le
  have hBF : MeasurableSet[F] B := by
    have : MeasurableSpace.comap (ζ (3 / 2)) inferInstance ≤ F :=
      le_iSup₂ (f := fun r (_ : r ∈ Set.Icc (0 : ℝ) 2) =>
        MeasurableSpace.comap (ζ r) (inferInstance : MeasurableSpace ℝ)) (3 / 2)
        ⟨by norm_num, by norm_num⟩
    exact this _ ⟨Set.Ici 4, measurableSet_Ici, rfl⟩
  have hint : Integrable (A.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hAm
  have key := setIntegral_condExp hF hint hBF
  rw [setIntegral_congr_ae hBm (Filter.Eventually.mono H fun x hx _ => hx)] at key
  rw [setIntegral_const, integral_indicator_one hAm, measureReal_restrict_apply hAm,
    disjointAB] at key
  simp only [measureReal_empty, smul_eq_mul] at key
  have hApos : 0 < P.real A := ENNReal.toReal_pos A_pos (measure_ne_top _ _)
  have hBpos : 0 < P.real B := ENNReal.toReal_pos B_pos (measure_ne_top _ _)
  have := mul_pos hBpos hApos
  linarith

end MO361034

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361034.main) := MO361034.disproof
