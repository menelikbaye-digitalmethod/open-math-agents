import Mathlib

/-!
# Properties of 8-contraction-critical graphs with no K_7 minor

Source: https://arxiv.org/abs/2208.07335
Credit: @max-otc

Claim: every 8-contraction-critical graph with no K_7 minor has at most one vertex of degree 8.
Here G is 8-contraction-critical if it is not 7-colorable but every proper minor is 7-colorable.
Conventions: graphs are finite simple graphs. A minor is defined through branch sets
(pairwise disjoint, nonempty, connected, with an edge between the branch sets of adjacent vertices).
A proper minor is a minor that is not isomorphic to G.
Not stated here: the surrounding remarks on Hadwiger's conjecture (the open 7-colorability claim).
-/

namespace OMA.S_arxiv_2208_07335

/-- `H` is a minor of `G`, witnessed by branch sets. -/
def IsMinor {W V : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : W → Set V,
    (∀ w, (f w).Nonempty) ∧
    (∀ w, (G.induce (f w)).Connected) ∧
    (∀ u v, u ≠ v → Disjoint (f u) (f v)) ∧
    (∀ u v, H.Adj u v → ∃ a ∈ f u, ∃ b ∈ f v, G.Adj a b)

/-- `G` is 8-contraction-critical: not 7-colorable, every proper minor is 7-colorable. -/
def IsCritical8 {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ G.Colorable 7 ∧
    ∀ (W : Type) (H : SimpleGraph W), IsMinor H G → ¬ Nonempty (H ≃g G) → H.Colorable 7

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsCritical8 G → ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G →
    {v : V | (G.neighborSet v).ncard = 8}.ncard ≤ 1 := by
  sorry

end OMA.S_arxiv_2208_07335
