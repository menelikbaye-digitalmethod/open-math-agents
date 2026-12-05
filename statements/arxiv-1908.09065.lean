import Mathlib

/-!
# A rooted graph whose cycles require four vertices to hit

Source: Minjeong Kang, O-joung Kwon, and Myounghwan Lee,
https://arxiv.org/abs/1908.09065, Theorem 1.1.

An S-cycle is written from one of its vertices in S, without repeating the
initial vertex at the end. The closing edge is required separately.
-/

namespace OMA.S_arxiv_1908_09065

/-- Continue from the current vertex along the list and then back to the root. -/
def Closes {V : Type} (G : SimpleGraph V) (root : V) : V → List V → Prop
  | u, [] => G.Adj u root
  | u, v :: tail => G.Adj u v ∧ Closes G root v tail

/-- A simple cycle containing a vertex of S and listed from such a vertex. -/
def RootCycle {V : Type} (G : SimpleGraph V) (S : Finset V) (cycle : List V) : Prop :=
  ∃ root : V, ∃ rest : List V, cycle = root :: rest ∧ root ∈ S ∧
    3 ≤ cycle.length ∧ cycle.Nodup ∧ Closes G root root rest

theorem main :
    ∃ (G : SimpleGraph (Fin 21)) (S : Finset (Fin 21)),
      (∃ p, RootCycle G S p) ∧
      (∀ p q, RootCycle G S p → RootCycle G S q → ∃ v, v ∈ p ∧ v ∈ q) ∧
      (∀ T : Finset (Fin 21), T.card ≤ 3 →
        ∃ p, RootCycle G S p ∧ ∀ v ∈ p, v ∉ T) := by
  sorry

end OMA.S_arxiv_1908_09065
