import Mathlib

/-!
# Hadwiger's conjecture in the language of graph homomorphisms, infinite case

Source: https://mathoverflow.net/questions/250164
Credit: @petepp2

Consider statement (S) for a simple graph `G`: if `G` is not complete, then `G` has a minor `M`,
not isomorphic to `G`, admitting a homomorphism `G → M`. For finite graphs (S) is equivalent to
Hadwiger's conjecture. Does (S) hold for every graph of infinite chromatic number?

A minor of `G` is a graph `M` on a type `W` with nonempty, pairwise disjoint branch sets
`B w ⊆ V`, each inducing a connected subgraph, such that adjacent `w, w'` have an edge of `G`
between `B w` and `B w'`. Infinite chromatic number means no proper colouring with finitely many
colours. We state the positive answer.
-/

namespace OMA.S_mo_250164

/-- MathOverflow 250164: statement (S) holds for every non-complete graph of infinite chromatic
number. -/
theorem main : ∀ (V : Type) (G : SimpleGraph V), (∀ n : ℕ, ¬ G.Colorable n) →
    (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v) →
    ∃ (W : Type) (M : SimpleGraph W) (B : W → Set V),
      (∀ w, (B w).Nonempty) ∧ Pairwise (fun w w' => Disjoint (B w) (B w')) ∧
      (∀ w, (G.induce (B w)).Connected) ∧
      (∀ w w', M.Adj w w' → ∃ x ∈ B w, ∃ y ∈ B w', G.Adj x y) ∧
      IsEmpty (G ≃g M) ∧ Nonempty (G →g M) := by
  sorry

end OMA.S_mo_250164
