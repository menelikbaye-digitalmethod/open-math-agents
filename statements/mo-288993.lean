import Mathlib

/-! Source: https://mathoverflow.net/questions/288993 -/

namespace OMA.S_mo_288993

/-- For each first clique, search only the induced graph on its common
non-neighbors outside the clique. -/
def enumerate {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset V × Finset V) :=
  (Finset.univ.powerset.filter fun s : Finset V => s.Nonempty ∧ G.IsClique s).biUnion fun s =>
    let available := Finset.univ.filter fun w => ∀ v ∈ s, v ≠ w ∧ ¬ G.Adj v w
    (available.powerset.filter fun t : Finset V => t.Nonempty ∧ G.IsClique t).image fun t => (s, t)

/-- This enumerates all ordered pairs of nonempty disjoint cliques with
no edge between them. The order labels the two output positions. -/
theorem main :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (s t : Finset V),
      (s, t) ∈ enumerate G ↔
        s.Nonempty ∧ t.Nonempty ∧ G.IsClique s ∧ G.IsClique t ∧
          Disjoint s t ∧ ∀ v ∈ s, ∀ w ∈ t, ¬ G.Adj v w := by sorry

end OMA.S_mo_288993
