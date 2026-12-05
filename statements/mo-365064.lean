import Mathlib

/-!
# From fractional matching to integral matching in tripartite hypergraphs

Source: https://mathoverflow.net/questions/365064
Credit: @zarnab222-dev

For a bipartite graph G = (X cup Y, E) with |X| <= |Y|, a fractional matching assigns nonnegative weights to
the edges so that the total weight at each vertex is at most 1; it is symmetric if the total weight is the
same value w_X at every vertex of X and the same value w_Y at every vertex of Y. The source states:
if G admits a symmetric fractional matching with w_X = 1, then G admits an X-perfect matching.
This states that claim for finite X and Y.
Encoding: the edges are given by a relation adj on X x Y; the weights by w : X -> Y -> R, nonnegative and
zero off the edges; an X-perfect matching is an injective map f : X -> Y with adj x (f x) for all x.
-/

namespace OMA.S_mo_365064

theorem main : ∀ (X Y : Type) [Fintype X] [Fintype Y] (adj : X → Y → Prop) (w : X → Y → ℝ) (wY : ℝ),
    Fintype.card X ≤ Fintype.card Y →
    (∀ x y, 0 ≤ w x y) → (∀ x y, ¬ adj x y → w x y = 0) →
    (∀ x, ∑ y, w x y = 1) → (∀ y, ∑ x, w x y = wY) → wY ≤ 1 →
    ∃ f : X → Y, Function.Injective f ∧ ∀ x, adj x (f x) := by
  sorry

end OMA.S_mo_365064
