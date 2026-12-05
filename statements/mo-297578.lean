import Mathlib

/-!
# 2,3-Flows on 4-edge-connected graphs

Source: https://mathoverflow.net/questions/297578
Credit: @marcusbuffett

Index the edges of a finite loopless undirected multigraph by a finite type.
Choosing an ordered pair of endpoints for each edge gives a reference orientation.
A signed integer current in that orientation has zero net outflow at every vertex.
-/

namespace OMA.S_mo_297578

def FourEdgeConnected {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) : Prop :=
  ∀ s : Finset V, s.Nonempty → s ≠ Finset.univ →
    4 ≤ (Finset.univ.filter fun e => (tail e ∈ s) ≠ (head e ∈ s)).card

def HasFlow {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V) : Prop :=
  ∃ f : E → ℤ, (∀ e, f e = 2 ∨ f e = -2 ∨ f e = 3 ∨ f e = -3) ∧
    ∀ v, (∑ e, ((if tail e = v then f e else 0) - (if head e = v then f e else 0))) = 0

theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
      (∀ e, tail e ≠ head e) → FourEdgeConnected tail head → HasFlow tail head := by
  sorry

end OMA.S_mo_297578
