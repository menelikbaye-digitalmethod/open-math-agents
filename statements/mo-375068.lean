import Mathlib

/-!
# A stable space of a class is unique up to homeomorphism

Source: https://mathoverflow.net/questions/375068
Credit: @zarnab222-dev

The question defines: an element X of a class of topological spaces is the stable space for that
class if for every space Y in the class, X x Y is homeomorphic to X; and it notes: a stable space
for a given class, if it exists, is topologically unique. This file states that remark. A class
of spaces is a predicate on topological spaces (types in `Type` with a topology); any two stable
members of the same class are homeomorphic.
-/

namespace OMA.S_mo_375068

/-- `X` is a stable space for the class `C`: it lies in `C` and absorbs every member of `C`. -/
def IsStable (C : ∀ α : Type, TopologicalSpace α → Prop) (X : Type) [tX : TopologicalSpace X] :
    Prop :=
  C X tX ∧ ∀ (Y : Type) (tY : TopologicalSpace Y), C Y tY → Nonempty ((X × Y) ≃ₜ X)

theorem main : ∀ (C : ∀ α : Type, TopologicalSpace α → Prop) (X X' : Type)
    [TopologicalSpace X] [TopologicalSpace X'], IsStable C X → IsStable C X' →
    Nonempty (X ≃ₜ X') := by
  sorry

end OMA.S_mo_375068
