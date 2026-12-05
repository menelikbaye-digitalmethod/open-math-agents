import Mathlib
/-! # The plus construction on a category equipped with a coverage
Source: https://mathoverflow.net/questions/514347
Under the stated coverage axiom alone the requested map need not exist:
there may be no covering families at all. This counterexample obstructs even
an objectwise component into ANY quotient of covering matching families,
hence in particular the usual plus quotient, regardless of its equivalence relation.
-/
namespace OMA.S_mo_514347
open CategoryTheory Opposite
universe u
structure Matching {C : Type u} [SmallCategory C] (K : Coverage C)
    (P : Cᵒᵖ ⥤ Type u) (X : C) where
  cover : Presieve X
  covering : cover ∈ K.coverings X
  family : cover.FamilyOfElements P
  compatible : family.Compatible

theorem main : ∃ (C : Type) (_ : SmallCategory C) (K : Coverage C)
    (P : Cᵒᵖ ⥤ Type) (X : C),
    ∀ E : Setoid (Matching K P X),
      IsEmpty (P.obj (op X) → Quotient E) := by sorry
end OMA.S_mo_514347
