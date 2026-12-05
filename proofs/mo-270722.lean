import OMAStatements.S_mo_270722
import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
private def ν : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1)
private instance : IsProbabilityMeasure ν := ⟨by norm_num [ν, ENNReal.inv_two_add_inv_two]⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270722.main) := by
  intro h
  have hd (f : ℝ → ℝ) (a : ℝ) : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hi (f : ℝ → ℝ) : Integrable f ν := (hd f 1).add_measure (hd f (-1))
  have hm : (∫ x : ℝ, x ∂ν) = 0 := by
    rw [ν, integral_add_measure (hd _ _) (hd _ _), integral_smul_measure, integral_smul_measure]
    simp [ENNReal.toReal_inv]
  have hv : (∫ x : ℝ, x ^ 2 ∂ν) = 1 := by
    rw [ν, integral_add_measure (hd _ _) (hd _ _), integral_smul_measure, integral_smul_measure]
    norm_num [ENNReal.toReal_inv]
  obtain ⟨α,C,ha,hC,N,h⟩ := h ν (hi id) hm (hi _) hv
  let n := N+2
  let P := Measure.pi (fun _ : Fin n => ν)
  have hx (i : Fin n) : Measure.map (fun ω : Fin n → ℝ => ω i) P = ν := by
    exact (measurePreserving_eval _ i).map_eq
  obtain ⟨g,hg,hg',-⟩ := h n (by omega) (Fin n → ℝ) P (fun i ω => ω i)
    (fun i => measurable_pi_apply i) (iIndepFun_pi (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id.aemeasurable)) hx
  let z : Fin n → ℝ := fun _ => 1
  have hz : P {z} ≠ 0 := by
    unfold P
    rw [Measure.pi_singleton (fun _ : Fin n => ν) z]
    norm_num [ν,z]
  have hz' : P {z} ≤ P (g ⁻¹' {g z}) := measure_mono (by simp)
  rw [← Measure.map_apply hg (measurableSet_singleton _), hg'] at hz'
  have hzero : gaussianReal 0 1 {g z} = 0 := gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _)
  exact hz (le_zero_iff.mp (hzero ▸ hz'))
