import Mathlib

/-!
# A thick triangulated subcategory as a homological kernel

Source: https://mathoverflow.net/questions/406497
Credit: @harryxo

Tim Campion asks when a thick subcategory of a triangulated category consists of
the objects whose shifts are sent by a homological functor into a weak Serre
subcategory of an abelian category. A comment proposes taking the zero
subcategory of abelian groups and using the Verdier quotient.

Formalization notes:
* The theorem answers the existence question for triangulated categories. The
  input is a triangulated object property stable under retracts, which models a
  thick full subcategory.
* The target is the category of abelian groups in a universe large enough for
  the product of representable functors on the quotient.
* The zero objects form a weak Serre subcategory. Mathlib's `homologicalKernel`
  gives the preimage in the question for this choice by testing every integer shift.
-/

namespace OMA.S_mo_406497

open CategoryTheory CategoryTheory.Limits

universe u v

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [IsTriangulated T]

theorem main : ∀ (P : ObjectProperty T) [P.IsTriangulated] [P.IsStableUnderRetracts],
    ∃ F : T ⥤ AddCommGrpCat.{max u v}, F.IsHomological ∧ F.homologicalKernel = P := by
  sorry

end OMA.S_mo_406497
