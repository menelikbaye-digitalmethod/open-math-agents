import Mathlib

/-! Source: https://mathoverflow.net/questions/469845 -/

namespace OMA.S_mo_469845

def RootedCycles {V : Type} (G : SimpleGraph V) :=
  Σ v : V, {w : G.Walk v v // w.IsCycle}

/-- Even graphs with at most as many rooted oriented simple cycles as
vertices can contain every finite nonempty graph as an induced subgraph.
In particular, having polynomially many cycles does not bound treewidth:
the induced subgraphs can be arbitrarily large complete graphs. -/
theorem main : ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    ∃ n : ℕ, ∃ H : SimpleGraph (V ⊕ Fin n), Nonempty (G ↪g H) ∧
      Nat.card (RootedCycles H) ≤ Fintype.card (V ⊕ Fin n) := by sorry

end OMA.S_mo_469845
