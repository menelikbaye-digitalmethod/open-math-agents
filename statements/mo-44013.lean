import Mathlib

/-!
Source: https://mathoverflow.net/questions/44013

The asker calls a subset `S` of a lattice with bottom *mutually disjoint* if for every `x ∈ S`
the supremum of `S \ {x}` exists and meets `x` in `⊥`, and says that `⊓` *preserves
disjointness* if `{s₁ ⊓ s₂ | s₁ ∈ S₁, s₂ ∈ S₂}` is mutually disjoint whenever `S₁` and `S₂` are.
The question asks what such lattices are called; its mathematical content, settled by the
answer, is whether this property is automatic, so `main` states that every lattice with a
bottom element has it. The supremum is only required to exist (`IsLUB`), as in the question,
and `⊥` is the asker's `∅`; only a bottom element is assumed, since the definition needs no top.
-/

namespace OMA.S_mo_44013

/-- `S` is mutually disjoint: for each `x ∈ S`, `S \ {x}` has a supremum, and it meets `x`
in `⊥`. -/
def MutuallyDisjoint {L : Type*} [Lattice L] [OrderBot L] (S : Set L) : Prop :=
  ∀ x ∈ S, ∃ y, IsLUB (S \ {x}) y ∧ x ⊓ y = ⊥

theorem main : ∀ (L : Type) [Lattice L] [OrderBot L] (S₁ S₂ : Set L),
    MutuallyDisjoint S₁ → MutuallyDisjoint S₂ →
      MutuallyDisjoint (Set.image2 (· ⊓ ·) S₁ S₂) := by sorry

end OMA.S_mo_44013
