import OMAStatements.S_mo_235845
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_235845.main := by
  intro α center radius hα hd huniq r
  have hmin : minpoly ℚ (α + (r : ℂ)) = (minpoly ℚ α).comp (X - C r) := by
    have := minpoly.add_algebraMap (A := ℚ) α r
    simpa using this
  refine ⟨?_, hmin.symm, ?_, ?_, ?_⟩
  · exact add_mem (IntermediateField.mem_adjoin_simple_self ℚ α)
      (IntermediateField.algebraMap_mem _ r)
  · rw [natDegree_comp]
    simp
  · rw [dist_add_right]; exact hd
  · intro z hz hq
    have h1 : dist (z - (r : ℂ)) center < radius := by
      have : dist z (center + (r : ℂ)) = dist (z - (r : ℂ)) center := by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; ring
      rw [← this]; exact hz
    have h2 : aeval (z - (r : ℂ)) (minpoly ℚ α) = 0 := by
      rw [aeval_comp] at hq
      simpa using hq
    have := huniq _ h1 h2
    rw [← this]; ring
