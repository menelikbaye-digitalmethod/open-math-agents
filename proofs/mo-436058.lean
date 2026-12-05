import OMAStatements.S_mo_436058
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436058.main := by
  intro n f S C hf ha hS he hC hSC
  refine ⟨C, ?_, ?_, ?_⟩
  · exact hC
  · intro x
    exact C.subtypeL.analyticAt x
  · intro x hx
    apply (hC (f x)).mpr
    apply (hSC (f x)).mp
    have hxfix : S x = x := (hSC x).mpr ((hC x).mp hx)
    have hcomm : f x = S (f x) := by
      simpa [hxfix] using he x
    exact hcomm.symm
