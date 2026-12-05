import Mathlib

/-! # Monoidal properties of cotriple resolutions
Source: https://mathoverflow.net/questions/250325

We test the proposed inheritance of the chosen cartesian tensor on the discrete
category of objects. This is the prerequisite for the proposed Day convolution.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_250325

theorem main :
    ∀ (C : Type) [Category C] [HasFiniteProducts C]
      (P : C → C → C)
      (fst : ∀ X Y, P X Y ⟶ X) (snd : ∀ X Y, P X Y ⟶ Y),
      (∀ X Y, Nonempty (IsLimit (BinaryFan.mk (fst X Y) (snd X Y)))) →
      ∃ M : MonoidalCategory (Discrete C),
        Nonempty (@SymmetricCategory (Discrete C) _ M) ∧
        ∀ X Y : C, @MonoidalCategoryStruct.tensorObj (Discrete C) _ M.toMonoidalCategoryStruct
          (Discrete.mk X) (Discrete.mk Y) = Discrete.mk (P X Y) := by
  sorry

end OMA.S_mo_250325
