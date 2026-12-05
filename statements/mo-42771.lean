import Mathlib

/-!
# edge disjoint covers of graphs by paths

Source: https://mathoverflow.net/questions/42771
Credit: @marcusbuffett
-/

namespace OMA.S_mo_42771

open scoped BigOperators

open SimpleGraph

/-- Each set of internal vertices must have at least as many outgoing
edges as vertices if all internal vertices can be evacuated by edge-disjoint
paths. The injection also expresses the cut obstruction for infinite graphs. -/
theorem main : ∀ {V : Type*} (G : SimpleGraph V) (I : Set V)
    (target : I → V) (_ : ∀ v, target v ∉ I)
    (p : (v : I) → G.Walk v.1 (target v))
    (_ : ∀ v, (p v).IsPath)
    (_ : Pairwise fun v w => Disjoint (p v).edgeSet (p w).edgeSet)
    (S : Set V), S ⊆ I →
    Nonempty (S ↪ {e : Sym2 V // ∃ a ∈ S, ∃ b ∉ S, G.Adj a b ∧ e = s(a, b)}) := by
  sorry

end OMA.S_mo_42771
