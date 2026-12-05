import Mathlib

/-! # Union star symbol in set theory
Source: https://mathoverflow.net/questions/379804

The operation below is the natural lift of ordinary set union from lineage
sets to families of lineage sets.  It is the binary operation whose outputs
are all unions of one member of each input family.  The theorem records its
membership rule together with the commutative, associative, distributive, and
zero laws that explain its semiring-style use.
-/
namespace OMA.S_mo_379804

def unionStar {α : Type*} (A B : Set (Set α)) : Set (Set α) :=
  Set.image2 (· ∪ ·) A B

theorem main : ∀ {α : Type*} (A B C : Set (Set α)),
    (∀ X, X ∈ unionStar A B ↔ ∃ a ∈ A, ∃ b ∈ B, X = a ∪ b) ∧
    unionStar A B = unionStar B A ∧
    unionStar (unionStar A B) C = unionStar A (unionStar B C) ∧
    unionStar A (B ∪ C) = unionStar A B ∪ unionStar A C ∧
    unionStar A ∅ = ∅ ∧
    unionStar ∅ A = ∅ := by sorry

end OMA.S_mo_379804
