import Mathlib

/-!
# An Abelian quotient ring by socle

Source: https://mathoverflow.net/questions/291485
Credit: @Andyi955

Let `R` be a ring with identity whose right socle `S` contains all nilpotent elements of `R`.
The question asks whether the quotient ring `R / S` is necessarily an abelian ring, meaning
a ring in which every idempotent element is central.

Conventions:
* Right ideals of `R` are modeled as `Submodule Rᵐᵒᵖ R`, where `MulOpposite.op r • x = x * r`.
* The right socle `rightSocle R` is the sum (`sSup`) of all minimal right ideals (atoms in the
  lattice `Submodule Rᵐᵒᵖ R`).
* Because left multiplication maps every minimal right ideal to either `⊥` or a minimal right
  ideal, `rightSocle R` is already a two-sided ideal of `R`. Hence its two-sided span
  `rightSocleIdeal R := TwoSidedIdeal.span (rightSocle R : Set R)` has the same underlying set
  as `rightSocle R`, and `(rightSocleIdeal R).ringCon.Quotient` is the quotient ring `R / S`.
-/

namespace OMA.S_mo_291485

/-- The right socle of a ring `R`, defined as the sum of all minimal right ideals of `R`
(atoms in the lattice of right ideals `Submodule Rᵐᵒᵖ R`). -/
noncomputable def rightSocle (R : Type*) [Ring R] : Submodule Rᵐᵒᵖ R :=
  sSup {I : Submodule Rᵐᵒᵖ R | IsAtom I}

/-- The right socle of `R` as a two-sided ideal of `R`. Since `rightSocle R` is already closed
under left multiplication, its two-sided span has the exact same underlying set. -/
noncomputable def rightSocleIdeal (R : Type*) [Ring R] : TwoSidedIdeal R :=
  TwoSidedIdeal.span (rightSocle R : Set R)

/-- A ring is abelian if every idempotent element is central. -/
def IsAbelianRing (A : Type*) [Ring A] : Prop :=
  ∀ e : A, IsIdempotentElem e → ∀ x : A, e * x = x * e

/-- If the right socle `S` of a unital ring `R` contains every nilpotent element of `R`,
then the quotient ring `R / S` is abelian. -/
theorem main :
    ∀ (R : Type*) [Ring R],
      (∀ x : R, IsNilpotent x → x ∈ rightSocle R) →
      IsAbelianRing (rightSocleIdeal R).ringCon.Quotient := by
  sorry

end OMA.S_mo_291485
