import Mathlib
/-! # Making the analogy of finiteness and compactness precise
Source: https://mathoverflow.net/questions/450121

The common criterion is that every nonempty directed covering family of admissible
subobjects contains the whole object. Admissible subobjects are all subsets in Set
and open subsets in Top (open embeddings).
-/
namespace OMA.S_mo_450121
universe u
def DirectedCoverCompact (X : Type u) (admissible : Set X → Prop) : Prop :=
  ∀ (ι : Type u) [Nonempty ι] (U : ι → Set X),
    (∀ i, admissible (U i)) → Directed (· ⊆ ·) U →
    (⋃ i, U i) = Set.univ → ∃ i, U i = Set.univ
theorem main :
    (∀ (X : Type u), DirectedCoverCompact X (fun _ => True) ↔ Finite X) ∧
    (∀ (X : Type u) (t : TopologicalSpace X),
      DirectedCoverCompact X (@IsOpen X t) ↔ @IsCompact X t Set.univ) := by sorry
end OMA.S_mo_450121
