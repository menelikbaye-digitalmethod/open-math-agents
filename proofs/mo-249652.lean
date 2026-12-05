import OMAStatements.S_mo_249652
import Mathlib
open MeasureTheory Set OMA.S_mo_249652
theorem OMA.solution : type_of% @OMA.S_mo_249652.main := by
 intro a b hab u v huv h
 let L : Jet →L[ℝ] X := (ContinuousLinearMap.snd ℝ X X).comp (ContinuousLinearMap.snd ℝ X (X × X))
 rcases h with ⟨hu,hv,h⟩
 refine ⟨L.comp_memLp' hu, L.comp_memLp' hv, ?_⟩
 intro φ hφ hc hs
 obtain ⟨hi,hj,he⟩ := h φ hφ hc hs
 refine ⟨?_, ?_, ?_⟩
 · convert L.integrable_comp hi using 1
   rfl
 · convert L.integrable_comp hj using 1
   rfl
 · have e := congrArg L he
   rw [← L.integral_comp_comm hi, map_neg, ← L.integral_comp_comm hj] at e
   convert e using 1 <;> rfl
