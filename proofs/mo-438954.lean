import OMAStatements.S_mo_438954
import Mathlib
open MeasureTheory
open scoped ENNReal
open OMA.S_mo_438954
private lemma halfsum (t : ℝ≥0∞) : (2:ℝ≥0∞)⁻¹ * t + (2:ℝ≥0∞)⁻¹ * t = t := by
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
private lemma prob (r : ℝ) : IsProbabilityMeasure (law r) := by
  constructor
  simp [law, pairLaw, Measure.add_apply, Measure.smul_apply, ENNReal.inv_two_add_inv_two]
private lemma supported (r : ℝ) (hr : 0 < r) : ∀ᵐ x ∂law r, |x| = r := by
  rw [ae_iff]
  have hm : MeasurableSet {x : ℝ | ¬ |x| = r} := (isClosed_eq continuous_abs continuous_const).measurableSet.compl
  simp [law, pairLaw, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hm, abs_of_pos hr]

theorem OMA.solution : type_of% @OMA.S_mo_438954.main := by
  constructor
  · intro r _
    refine ⟨prob r, ?_⟩
    simp [law, pairLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, halfsum]
  intro a b ha hb
  apply le_antisymm
  · let γ := pairLaw (a,b) (-a,-b)
    have hm : γ.map Prod.fst = law a ∧ γ.map Prod.snd = law b := by
      constructor <;> simp [γ, law, pairLaw, Measure.map_add, measurable_fst, measurable_snd, Measure.map_smul]
    apply iInf_le_of_le (⟨γ,hm⟩ : {γ : Measure (ℝ × ℝ) // γ.map Prod.fst = law a ∧ γ.map Prod.snd = law b})
    have he : (-a + b)^2 = (a-b)^2 := by ring
    simp [γ, pairLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, he, halfsum]
  · apply le_iInf
    intro γ
    have h₁ : ∀ᵐ p ∂γ.val, |p.1| = a := by
      apply ae_of_ae_map (p := fun x : ℝ => |x| = a) measurable_fst.aemeasurable
      rw [γ.property.1]; exact supported a ha
    have h₂ : ∀ᵐ p ∂γ.val, |p.2| = b := by
      apply ae_of_ae_map (p := fun x : ℝ => |x| = b) measurable_snd.aemeasurable
      rw [γ.property.2]; exact supported b hb
    have hmass := congrArg (fun m : Measure ℝ => m Set.univ) γ.property.1
    have := prob a
    have hm : γ.val Set.univ = 1 := by simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using hmass
    calc
      _ = ∫⁻ _p : ℝ × ℝ, ENNReal.ofReal ((a-b)^2) ∂γ.val := by simp [hm]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [h₁,h₂] with p hp hq
        apply ENNReal.ofReal_le_ofReal
        rw [← hp, ← hq]
        exact sq_le_sq.mpr (abs_abs_sub_abs_le _ _)
