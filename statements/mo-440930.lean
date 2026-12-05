import Mathlib

/-!
# The right-unit diagram for closed modules

Source: https://mathoverflow.net/questions/440930
Credit: @harryxo

The question asks whether the coherence diagrams follow from the data in Definition
10.1.3 of Categorical Homotopy Theory. This statement formalizes the suggested negative
answer by asking for an instance in which the right-unit diagram fails.

Formalization notes:
* An example may take the module category to be the enriching category itself, with
  the action given by tensor. Closedness and symmetry supply the two adjunctions of
  the tensor with the internal hom, and the remaining instances make it a cosmos.
* `a` and `u` are the two natural isomorphisms in the question. They are separate from
  the coherent associator and unitors of the ambient monoidal category.
* The two arrows compared have source `(A ⊗ 𝟙_ C) ⊗ M` and target `A ⊗ M`.
  They are the top-then-right and left paths of the second displayed diagram.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_mo_440930

def HasRightUnitCounterexample (C : Type 1) [Category.{0} C] [MonoidalCategory C] : Prop :=
  ∃ (a : leftAssocTensor C ≅ rightAssocTensor C)
    (u : tensorUnitLeft C ≅ 𝟭 C) (A M : C),
    a.hom.app (A, 𝟙_ C, M) ≫ (A ◁ u.hom.app M) ≠ (ρ_ A).hom ▷ M

theorem main : ∃ (C : Type 1) (cat : Category.{0} C),
    letI := cat
    ∃ mon : MonoidalCategory C,
      letI := mon
      Nonempty (SymmetricCategory C) ∧ Nonempty (MonoidalClosed C) ∧
      Nonempty (HasLimits C) ∧ Nonempty (HasColimits C) ∧
      HasRightUnitCounterexample C := by
  sorry

end OMA.S_mo_440930
