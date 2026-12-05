import Mathlib

/-!
# Classification of cycle-conformal braces

Source: https://arxiv.org/html/2602.07331v1, Conjectures 1.4 and 1.5

A brace is a 2-connected bipartite graph whose matchings of size at
most two extend to perfect matchings. A cycle is conformal if deleting
its vertices leaves a graph with a perfect matching.
-/

namespace OMA.S_arxiv_2602_07331

def HasPerfectMatching {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ M : G.Subgraph, M.IsPerfectMatching

def IsBrace {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  4 ≤ n ∧ G.IsBipartite ∧ G.Connected ∧
    (∀ v : Fin n, (G.induce {w | w ≠ v}).Connected) ∧
    ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ 2 →
      ∃ N : G.Subgraph, N.IsPerfectMatching ∧ M ≤ N

def IsCycleConformal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  HasPerfectMatching G ∧
    ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → Even p.length →
      HasPerfectMatching (G.induce {w | w ∉ p.support})

def IsCompleteBipartite {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ) : Prop :=
  Nonempty (G ≃g completeBipartiteGraph (Fin a) (Fin b))

theorem main :
    (∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsBrace G → IsCycleConformal G →
      ∀ d : ℕ, 2 ≤ d → (∀ v : Fin n, (G.neighborSet v).ncard = d) →
        IsCompleteBipartite G d d) ∧
    (∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsBrace G → IsCycleConformal G →
      ∃ a b : ℕ, IsCompleteBipartite G a b) := by
  sorry

end OMA.S_arxiv_2602_07331
