import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1

-- Graph Conjecture 189. Large-order decomposition and integration by @ali-hamdan-007.
open SimpleGraph Finset
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1

/-- A circumference bound on induced subgraphs with one exceptional vertex. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (S : Finset V) (z : V), z ∈ S → ∀ q : ℕ, 3 ≤ S.card → 2*q < S.card →
    (∀ u ∈ S, (G.induce (S.erase u : Set V)).Preconnected) →
    (∀ u ∈ S, u ≠ z → q ≤ (G.neighborFinset u ∩ S).card) →
    ∃ a, ∃ Q : G.Walk a a, Q.IsCycle ∧ (∀ v ∈ Q.support, v ∈ S) ∧ 2*q ≤ Q.length

/-- Use the circumference bound on the three-connected part of the order window. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, distEven G x ≤ 1 + secondSmallestDegree G) →
    7 ≤ secondSmallestDegree G → Fintype.card V ≤ 5 * secondSmallestDegree G - 5 →
    3 ≤ G.minDegree → 3 ≤ G.vertexConnectivity →
    (∀ (S : Finset V) (z : V), z ∈ S → ∀ q : ℕ, 3 ≤ S.card → 2*q < S.card →
    (∀ u ∈ S, (G.induce (S.erase u : Set V)).Preconnected) →
    (∀ u ∈ S, u ≠ z → q ≤ (G.neighborFinset u ∩ S).card) →
    ∃ a, ∃ Q : G.Walk a a, Q.IsCycle ∧ (∀ v ∈ Q.support, v ∈ S) ∧ 2*q ≤ Q.length) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- Beyond that order window, the interval of second-smallest degrees seven through twenty-one. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, distEven G x ≤ 1 + secondSmallestDegree G) →
    7 ≤ secondSmallestDegree G → secondSmallestDegree G ≤ 21 →
    5 * secondSmallestDegree G - 4 ≤ Fintype.card V →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- The remaining graphs in the registered larger-order case, retaining its Ore obstruction. -/
def H4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, distEven G x ≤ 1 + secondSmallestDegree G) →
    2 * secondSmallestDegree G + 3 ≤ Fintype.card V →
    (∀ c : V, (G.induce {x | x ≠ c}).Connected) →
    3 * secondSmallestDegree G + 3 ≤ Fintype.card V →
    (∃ u w v : V,
      G.Adj u w ∧ G.Adj w v ∧ ¬ G.Adj u v ∧
      secondSmallestDegree G ≤ G.degree u ∧ secondSmallestDegree G ≤ G.degree v ∧
      G.degree u < G.degree w ∧ G.degree v < G.degree w ∧
      G.degree u + G.degree v <
        (G.neighborFinset u ∪ G.neighborFinset w ∪ G.neighborFinset v).card ∧
      Fintype.card V ≤ 3 * secondSmallestDegree G + 1 +
        secondSmallestDegree G * (G.degree w - max (G.degree u) (G.degree v))) →
    ¬ (7 ≤ secondSmallestDegree G ∧ Fintype.card V ≤ 5 * secondSmallestDegree G - 5 ∧
      3 ≤ G.minDegree ∧ 3 ≤ G.vertexConnectivity) →
    ¬ (7 ≤ secondSmallestDegree G ∧ secondSmallestDegree G ≤ 21 ∧
      5 * secondSmallestDegree G - 4 ≤ Fintype.card V) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → H3 → H4 → OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1.H2 := by
  intro cycles bounded beyond remaining V _ _ _ G _ connected cap short deletions large obstruction
  classical
  by_cases window : 7 ≤ secondSmallestDegree G ∧ Fintype.card V ≤ 5 * secondSmallestDegree G - 5 ∧
      3 ≤ G.minDegree ∧ 3 ≤ G.vertexConnectivity
  · exact bounded G connected cap window.1 window.2.1 window.2.2.1 window.2.2.2 (cycles G)
  by_cases highOrder : 7 ≤ secondSmallestDegree G ∧ secondSmallestDegree G ≤ 21 ∧
      5 * secondSmallestDegree G - 4 ≤ Fintype.card V
  · exact beyond G connected cap highOrder.1 highOrder.2.1 highOrder.2.2
  exact remaining G connected cap short deletions large obstruction window highOrder

end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1
