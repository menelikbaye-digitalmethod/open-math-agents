import Mathlib

/-! Source: https://mathoverflow.net/questions/85826 -/

namespace OMA.S_mo_85826

/-- Degree as the cardinality of the neighbor set of a finite graph. -/
noncomputable def degreeOf {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (G.neighborSet v)

/-- Any bounded degree distribution is realized at every vertex by a random finite simple graph obtained from regular bipartite graphs. -/
theorem main : ∀ (n : ℕ) [NeZero n] (p : PMF (Fin (n + 1))),
    ∃ P : PMF (SimpleGraph (Sum (ZMod n) (ZMod n))),
      ∀ v, P.map (degreeOf · v) = p.map Fin.val := by sorry

end OMA.S_mo_85826
