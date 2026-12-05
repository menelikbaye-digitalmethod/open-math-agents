import Mathlib

namespace OMA.S_mo_27083

theorem main : ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V),
    G.Connected → ∃ w : G.Walk v v,
      ∀ e : Sym2 V, e ∈ G.edgeSet → w.edges.count e = 2 := by
  sorry

end OMA.S_mo_27083
