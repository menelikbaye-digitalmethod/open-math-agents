import Mathlib

/-!
# Local compactness of a dense complete Archimedean ordered abelian group with finite covering dimension

Source: https://mathoverflow.net/questions/510172
Credit: @Aryan-Poonacha

Does a densely ordered, Dedekind-complete, Archimedean topological abelian group of finite covering dimension necessarily admit a locally compact group topology compatible with its algebraic and order structure?
The order is linear, as in the source's invocation of Hölder's theorem.
The witness is the given order topology. The proposed reformulation asking
for an isomorphism to a Euclidean group is omitted.
The question had no accepted answer on 2026-11-29 UTC.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_510172

/-- A finite open cover has a finite open refinement of multiplicity at most n + 1,
with the same n for every cover. -/
def finiteCoveringDimension (G : Type*) [TopologicalSpace G] : Prop :=
  ∃ n : ℕ, ∀ C : Set (Set G), C.Finite →
    (∀ U ∈ C, IsOpen U) → Set.sUnion C = Set.univ →
    ∃ D : Set (Set G), D.Finite ∧ (∀ V ∈ D, IsOpen V) ∧
      Set.sUnion D = Set.univ ∧ (∀ V ∈ D, ∃ U ∈ C, V ⊆ U) ∧
      ∀ x : G, Set.ncard {V : Set G | V ∈ D ∧ x ∈ V} ≤ n + 1

theorem main : ∀ (G : Type*) [AddCommGroup G] [ConditionallyCompleteLinearOrder G]
    [IsOrderedAddMonoid G] [DenselyOrdered G] [TopologicalSpace G]
    [OrderTopology G] [T2Space G] [IsTopologicalAddGroup G],
    (∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a) →
    finiteCoveringDimension G →
    ∃ t : TopologicalSpace G,
      letI : TopologicalSpace G := t
      OrderTopology G ∧ IsTopologicalAddGroup G ∧ LocallyCompactSpace G := by
  sorry

end OMA.S_mo_510172
