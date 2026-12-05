import Mathlib

/-!
Source: https://mathoverflow.net/questions/167980

A ring means an associative ring with identity (Mathlib's `Ring`). Left ideals are `Submodule R R`,
right ideals are `Submodule Rᵐᵒᵖ R`. Mathlib has no socle of a ring, so the socle is defined here
as the sum of the minimal (nonzero) one-sided ideals. The question does not say whether the left
or the right socle is meant, so both readings are stated: under each, some ring has a socle that
is cyclic as a left ideal but not finitely generated as a right ideal.
-/

namespace OMA.S_mo_167980

/-- The left socle of `R`: the sum of the minimal left ideals. -/
def leftSocle (R : Type*) [Ring R] : Submodule R R :=
  sSup {I : Submodule R R | IsAtom I}

/-- The right socle of `R`: the sum of the minimal right ideals. -/
def rightSocle (R : Type*) [Ring R] : Submodule Rᵐᵒᵖ R :=
  sSup {I : Submodule Rᵐᵒᵖ R | IsAtom I}

theorem main :
    (∃ (R : Type) (_ : Ring R), (leftSocle R).IsPrincipal ∧
      ¬ ∃ N : Submodule Rᵐᵒᵖ R, N.FG ∧ (N : Set R) = leftSocle R) ∧
    (∃ (R : Type) (_ : Ring R),
      (∃ N : Submodule R R, N.IsPrincipal ∧ (N : Set R) = rightSocle R) ∧
      ¬ (rightSocle R).FG) := by sorry

end OMA.S_mo_167980
