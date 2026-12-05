import Mathlib

/-!
# Bounding a graph invariant

Source: https://mathoverflow.net/questions/268478
Problem on MathOverflow (CC BY-SA 3.0).

For a finite simple graph G = (V, E) with clique number k = omega(G), define
  q_a(G) = min_T min_{A subseteq T} (|T| - |A|),
where T is a transversal of the maximum cliques of G (meeting every k-clique)
and A is an independent subset of T, together with q(G) = q_a(G) / |V| and
  q_k = sup { q(G) : G is a finite nonempty simple graph with omega(G) = k }.

We prove the universal bounds 0 <= q(G) < 1 for every finite nonempty simple
graph G (hence 0 <= q_k <= 1 for every k >= 1) and determine the exact values
q_1 = 0 and q_2 = 1.
-/

open SimpleGraph

namespace OMA.S_mo_268478

/-- A finite vertex set T is a transversal of the maximum cliques of G if it
intersects every clique of size G.cliqueNum. -/
def IsMaxCliqueTransversal {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s : Finset V, G.IsNClique G.cliqueNum s → ∃ v ∈ T, v ∈ s

/-- The graph invariant q_a(G) = min_T min_{A subseteq T} (|T| - |A|), where T
is a transversal of all maximum cliques of G and A subseteq T is an independent
set in G. -/
noncomputable def qa {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf { m : ℕ | ∃ (T A : Finset V),
    IsMaxCliqueTransversal G T ∧ A ⊆ T ∧ G.IsIndepSet (A : Set V) ∧ m = T.card - A.card }

/-- The normalized invariant q(G) = q_a(G) / |V| for a finite graph on Fin n. -/
noncomputable def q {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  (qa G : ℝ) / (n : ℝ)

/-- The supremum q_k = sup { q(G) : G finite nonempty simple graph with omega(G) = k }. -/
noncomputable def qSup (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n ∧ G.cliqueNum = k ∧ r = q G }

theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n → 0 ≤ q G ∧ q G < 1) ∧
    (∀ k : ℕ, 1 ≤ k → 0 ≤ qSup k ∧ qSup k ≤ 1) ∧
    qSup 1 = 0 ∧
    qSup 2 = 1 := by
  sorry

end OMA.S_mo_268478
