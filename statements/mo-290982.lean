import Mathlib

/-!
# Universal abstract elementary classes and closure operators

Source: https://mathoverflow.net/questions/290982

The class of abelian groups is a universal class in the language of groups,
and its substructures are additive subgroups.  This theorem records both the
minimal-substructure characterization of the natural closure and the proposed
Urbanik exchange property for that closure on `ℤ`.
-/
namespace OMA.S_mo_290982

theorem main :
    (∀ (A : Set ℤ) (H : AddSubgroup ℤ),
      AddSubgroup.closure A ≤ H ↔ A ⊆ H) ∧
    (∀ (A : Set ℤ) (a b : ℤ),
      b ∈ AddSubgroup.closure (A ∪ {a}) →
      b ∉ AddSubgroup.closure A →
      a ∈ AddSubgroup.closure (A ∪ {b})) := by
  sorry

end OMA.S_mo_290982
