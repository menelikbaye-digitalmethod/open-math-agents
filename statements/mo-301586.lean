import Mathlib

namespace OMA.S_mo_301586

open SimpleGraph

private def InducedCycle {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {S : Set (Fin n) // ∃ m : ℕ, 3 ≤ m ∧ Nonempty (cycleGraph m ≃g G.induce S)}

/-- The common path has three edges and four distinct vertices. -/
private def sharesThreeEdgePath {n : ℕ} {G : SimpleGraph (Fin n)}
    (C D : InducedCycle G) : Prop :=
  ∃ p : Fin 4 ↪ Fin n, (∀ i, p i ∈ C.val ∩ D.val) ∧
    ∀ i : Fin 3, G.Adj (p i.castSucc) (p i.succ)

/-- MathOverflow 301586 (https://mathoverflow.net/questions/301586/).
If the graph has girth at least five and deleting any closed star
leaves its remaining vertices pairwise connected, then any two
induced cycles are linked by a chain of shared three-edge paths. -/
theorem main :
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), (5 : ℕ∞) ≤ G.egirth →
      (∀ v : Fin n, (G.induce {w | w ≠ v ∧ ¬ G.Adj v w}).Preconnected) →
      ∀ C D : InducedCycle G, Relation.ReflTransGen sharesThreeEdgePath C D := by
  sorry

end OMA.S_mo_301586
