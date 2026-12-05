import Mathlib

namespace OMA.S_arxiv_2108_13406

/-- A simple cycle with `l + 1` vertices, given in cyclic order. -/
def HasCycle {V : Type*} (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∃ f : Fin (l + 1) → V, Function.Injective f ∧
    (∀ i : Fin l, G.Adj (f i.castSucc) (f i.succ)) ∧ G.Adj (f (Fin.last l)) (f 0)

/-- David Davini and Craig Timmons, *Generalized sum-free sets and cycle
saturated regular graphs* (https://arxiv.org/abs/2108.13406), balanced
bipartite construction discussed after Theorem 1.2. On (2m) vertices the
balanced complete bipartite graph is (m)-regular and (C_{2k+1})-saturated
whenever (1 ≤ k < m). -/
theorem main :
    ∀ m k : ℕ, 0 < k → k < m →
      ∃ G : SimpleGraph (Bool × Fin m), (∀ x y, G.Adj x y ↔ x.1 ≠ y.1) ∧
        (∀ v, Nat.card (G.neighborSet v) = m) ∧ ¬ HasCycle G (2 * k) ∧
        ∀ x y, x ≠ y → ¬ G.Adj x y → HasCycle (G ⊔ SimpleGraph.edge x y) (2 * k) := by
  sorry

end OMA.S_arxiv_2108_13406
