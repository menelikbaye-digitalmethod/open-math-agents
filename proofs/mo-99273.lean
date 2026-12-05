import OMAStatements.S_mo_99273
import Mathlib
open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_99273.main := by
  intro X f F d γ A h k hk he
  have hp (n : ℕ) (v) : F.map (f ^ n) (γ v) = γ ((A ^ n).mulVec v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ' A]
      change F.map ((f ^ n) ≫ f) (γ v) = _
      rw [F.map_comp, ModuleCat.comp_apply, ih, h, Matrix.mulVec_mulVec]
  have hv (v : Fin d → ℚ) : (A ^ k).mulVec v = (1 : Matrix (Fin d) (Fin d) ℚ).mulVec v := by
    apply γ.injective
    rw [← hp, he]
    simp
  have ha : A ^ k = 1 := Matrix.ext_of_mulVec_single (fun j => hv _)
  simpa using congrArg Matrix.det ha
