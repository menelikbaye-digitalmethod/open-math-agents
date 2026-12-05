import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

namespace OMA.S_mo_317327

theorem main :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧
      Nontrivial
        (groupHomology
          (Rep.trivial (ZMod p) (Matrix.SpecialLinearGroup (Fin 2) ℝ) (ZMod p)) 3) := by
  sorry

end OMA.S_mo_317327
