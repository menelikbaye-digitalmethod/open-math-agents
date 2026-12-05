import Mathlib

/-! Source: https://mathoverflow.net/questions/243647 -/

namespace OMA.S_mo_243647

open CategoryTheory CategoryTheory.Limits

/-- Require composability to lift for every test object. This definition
of transitivity uses no pullbacks. -/
def TestTransitive {C : Type} [Category C] {R B : C} (l r : R ⟶ B) : Prop :=
  ∀ (T : C) (x y : T ⟶ R), x ≫ r = y ≫ l →
    ∃ z : T ⟶ R, z ≫ l = x ≫ l ∧ z ≫ r = y ≫ r

/-- Given the relevant product and coproduct, completeness is the
epimorphism condition for the two orientations of the relation. -/
def Complete {C : Type} [Category C] {R B : C} (l r : R ⟶ B)
    [HasBinaryProduct B B] [HasBinaryCoproduct R R] : Prop :=
  Epi (coprod.desc (prod.lift l r) (prod.lift r l))

/-- The test-object condition agrees with the composition criterion
whenever the matching pullback exists. For set-valued spans, the
completeness criterion is surjectivity of the two-orientation map. -/
theorem main :
    (∀ {C : Type} [Category C] {R B : C} (l r : R ⟶ B) [HasPullback r l],
      TestTransitive l r ↔
        ∃ z : pullback r l ⟶ R,
          z ≫ l = pullback.fst r l ≫ l ∧ z ≫ r = pullback.snd r l ≫ r) ∧
    (∀ {R B : Type} (l r : R → B),
      Epi (TypeCat.ofHom
        (Sum.elim (fun x => (l x, r x)) (fun x => (r x, l x)))) ↔
        ∀ a b : B, (∃ x, l x = a ∧ r x = b) ∨ (∃ x, l x = b ∧ r x = a)) := by sorry

end OMA.S_mo_243647
