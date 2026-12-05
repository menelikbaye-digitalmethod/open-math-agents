import OMAStatements.S_mo_50051
import Mathlib
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_50051.main := by
  intro A B DA DB hA hB da db hi center seam θ par
  have green := integral2_divergence_prod_of_hasFDerivAt A B DA DB 0 0 1 1
    hA.continuousOn hB.continuousOn (fun p _ => da p) (fun p _ => db p) hi
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => par t ht)
    ((hA.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
  have hz := intervalIntegral.integral_congr (μ := volume) center
  have hs := intervalIntegral.integral_congr (μ := volume) seam
  rw [green, hs, hz]
  simpa using congrArg (fun x : ℝ => (x : Real.Angle)) ht.symm
