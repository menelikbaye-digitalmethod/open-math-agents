import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1

-- Credit: @realTaki
/-!
Split the non-tournament case with degree bound k ≥ 2 by the presence of a short directed
cycle. A list of distinct vertices q 0 through q r with an arc back to q 0 has r+1 arcs.
This is an elementary special case, not a resolution of the conjecture.
-/
namespace OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- No directed cycle with at most k+1 arcs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    IsOriented G → (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (∀ v, k ≤ outdegree G v) → 2 ≤ k → ¬ (∃ r : ℕ, r ≤ k ∧ ∃ q : ℕ → V, (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)) → HasDirectedPathOfLength G (2*k)

/-- A counterexample would have a directed cycle with at most k+1 arcs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    IsOriented G → (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (∀ v, k ≤ outdegree G v) → 2 ≤ k → (∃ r : ℕ, r ≤ k ∧ ∃ q : ℕ → V, (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)) → HasDirectedPathOfLength G (2*k)

theorem main : H1 → H2 → OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1.H2 := by
  intro high low V _ _ G _ k hor hnt hd hk
  by_cases h : (∃ r : ℕ, r ≤ k ∧ ∃ q : ℕ → V, (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0))
  · exact low V G k hor hnt hd hk h
  · exact high V G k hor hnt hd hk h

end OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1
