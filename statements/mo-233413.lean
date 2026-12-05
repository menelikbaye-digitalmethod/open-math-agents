import Mathlib

/-! # Structures on the free path space object
Source: https://mathoverflow.net/questions/233413

The proposed ordinary-concatenation multiplication on free paths does not exist,
even for the connected unit interval. The two equations below are precisely the
usual concatenation prescription on the two halves of the parameter interval.
-/
namespace OMA.S_mo_233413

abbrev I := Set.Icc (0 : ℝ) 1
abbrev FreePath := C(I, I)

noncomputable def leftHalf (t : I) : I := ⟨t.val / 2, by
  constructor <;> nlinarith [t.property.1, t.property.2]⟩
noncomputable def rightHalf (t : I) : I := ⟨(t.val + 1) / 2, by
  constructor <;> nlinarith [t.property.1, t.property.2]⟩

theorem main : ConnectedSpace I ∧
    ¬ ∃ mul : FreePath → FreePath → FreePath,
      ∀ p q : FreePath, ∀ t : I,
        (mul p q (leftHalf t) = p t) ∧
        (mul p q (rightHalf t) = q t) := by sorry

end OMA.S_mo_233413
