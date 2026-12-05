import OMAStatements.S_mo_374226
import Mathlib
open OMA.S_mo_374226

theorem OMA.solution : type_of% @OMA.S_mo_374226.main := by
  intro V _ _ _
  let R : Test →L[ℝ] Test := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have hv (h : Test) (x) : R h x = star (h x) := rfl
  let C : Test →L⋆[ℂ] Test :=
    { toFun := R
      map_add' := R.map_add
      map_smul' := by
        intro c h
        ext x
        change star (c * h x) = star c * star (h x)
        simp [mul_comm]
      cont := R.continuous }
  have hi : Function.Involutive C := by
    intro h
    ext x
    change star (star (h x)) = h x
    simp
  refine ⟨C, hv, hi, ⟨(fun a => a.comp C), (fun b => b.comp C), ?_, ?_⟩, ?_, ?_⟩
  · intro a
    ext h
    exact congrArg a (hi h)
  · intro b
    ext h
    exact congrArg b (hi h)
  · intro a h
    rfl
  · intro a h
    exact congrArg a (hi h)
