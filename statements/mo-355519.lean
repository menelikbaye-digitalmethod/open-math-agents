import Mathlib

namespace OMA.S_mo_355519

/-- The nerve face relation keeps the cover indices, even for repeated cover sets. -/
def Face {I X : Type*} (U : I → Set X) (s : Finset I) : Prop :=
  ∃ x : X, ∀ i ∈ s, x ∈ U i

/-- Both constructions come from nerves. The second is the nerve of the tagged
union, written in two coordinates. On nonempty faces of the intersection
refinement its two nonempty coordinates are obtained by projection, with
rectangular completion as an order-preserving section. -/
theorem main :
    ∀ (I J X : Type) [DecidableEq I] [DecidableEq J] (U : I → Set X) (V : J → Set X),
      (∀ s : Finset (I × J),
        Face (fun p : I × J => U p.1 ∩ V p.2) s ↔
          ∃ x : X, (∀ i ∈ s.image Prod.fst, x ∈ U i) ∧
            (∀ j ∈ s.image Prod.snd, x ∈ V j)) ∧
      (∀ s : Finset I, ∀ t : Finset J,
        Face (Sum.elim U V) (s.disjSum t) ↔
          ∃ x : X, (∀ i ∈ s, x ∈ U i) ∧ (∀ j ∈ t, x ∈ V j)) ∧
      (∀ s : Finset (I × J), s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd)) ∧
      (∀ s : Finset I, ∀ t : Finset J, s.Nonempty → t.Nonempty →
        (s ×ˢ t).image Prod.fst = s ∧ (s ×ˢ t).image Prod.snd = t) := by
  sorry

end OMA.S_mo_355519
