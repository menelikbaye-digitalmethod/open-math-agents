import Mathlib

/-!
# Left duals and right duals are isomorphic in a semisimple rigid monoidal category

Source: https://mathoverflow.net/questions/462370
Credit: Yilmaz Caddesi

In a semisimple rigid monoidal abelian category (where tensoring is additive in each
argument and every object is isomorphic to a finite biproduct of simple objects), the
left dual `ᘁX` and the right dual `Xᘁ` of every object `X` are isomorphic, and in
particular `X` and `ᘁX` form an exact pairing (`ᘁX` is also a right dual of `X`).
-/

namespace OMA.S_mo_462370

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

/-- An abelian category is semisimple if every object is isomorphic to a finite biproduct
of simple objects. -/
def IsSemisimple (C : Type u) [Category.{v} C] [Abelian C] : Prop :=
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  ∀ X : C, ∃ (n : ℕ) (S : Fin n → C), (∀ i : Fin n, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S)

theorem main :
    ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [Abelian C]
      [MonoidalPreadditive C] [RigidCategory C],
      IsSemisimple C →
      ∀ X : C, Nonempty ((ᘁX) ≅ (Xᘁ)) ∧ Nonempty (ExactPairing X (ᘁX)) := by
  sorry

end OMA.S_mo_462370
