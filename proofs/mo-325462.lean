import OMAStatements.S_mo_325462
import Mathlib

/-!
Let `ν = ∑ μ_i`, a finite measure on the compact metric space `[0,1]`, hence weakly regular.
Bounded continuous functions are dense in `L¹(ν)`, so some continuous `g` has
`∫ |f - g| dν ≤ ε/2`; since `μ_i ≤ ν`, `|∫ g dμ_i - ∫ f dμ_i| ≤ ∫ |f - g| dμ_i ≤ ε/2 < ε`.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_325462.main := by
  intro f hf ⟨C, hC⟩ n μ hμ ε hε
  set ν : Measure (Set.Icc (0 : ℝ) 1) := ∑ i, μ i with hν
  have : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hfi : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hC x)
  obtain ⟨g, hg, hgi⟩ := hfi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  refine ⟨g.toContinuousMap, fun i => ?_⟩
  have hle : μ i ≤ ν := by
    rw [hν]; exact Finset.single_le_sum (f := μ) (fun _ _ => bot_le) (Finset.mem_univ i)
  have hfi' : Integrable f (μ i) := hfi.mono_measure hle
  have hgi' : Integrable (fun x => g x) (μ i) := hgi.mono_measure hle
  have hdi : Integrable (fun x => ‖f x - g x‖) ν := (hfi.sub hgi).norm
  calc |∫ x, g.toContinuousMap x ∂(μ i) - ∫ x, f x ∂(μ i)|
      = |∫ x, (f x - g x) ∂(μ i)| := by
        rw [integral_sub hfi' hgi', abs_sub_comm]; rfl
    _ ≤ ∫ x, ‖f x - g x‖ ∂(μ i) := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f x - g x‖ ∂ν :=
        integral_mono_measure hle (Filter.Eventually.of_forall fun x => norm_nonneg _) hdi
    _ ≤ ε / 2 := hg
    _ < ε := half_lt_self hε
