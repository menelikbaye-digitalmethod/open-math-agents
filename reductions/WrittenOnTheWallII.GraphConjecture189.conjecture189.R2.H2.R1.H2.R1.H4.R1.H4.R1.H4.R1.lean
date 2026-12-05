import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1

-- Graph 189. High-order separator arguments integrated by @ali-hamdan-007.
open SimpleGraph Finset
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1

/-- For degrees twenty-two through twenty-five, the fifth and sixth index order floors contradict the width budget. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, G.distEven x ≤ 1 + G.secondSmallestDegree) →
    22≤G.secondSmallestDegree → G.secondSmallestDegree≤25 → 5≤G.vertexConnectivity → (G.vertexConnectivity=5 → 7*G.secondSmallestDegree≤Fintype.card V+31) → ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- The proportional-connectivity range has a long cycle exceeding the scalar order limit. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, G.distEven x ≤ 1 + G.secondSmallestDegree) →
    26≤G.secondSmallestDegree → G.secondSmallestDegree≤3*G.vertexConnectivity → ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- Rotation and critical connectivity give two linked-cycle order bounds on a hypothetical counterexample. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, G.distEven x ≤ 1 + G.secondSmallestDegree) →
    26≤G.secondSmallestDegree → 5≤G.vertexConnectivity → 3*G.vertexConnectivity<G.secondSmallestDegree → ¬(∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) → ∀ d : ℕ, ((∃ (T : Finset V) (z : V), T.card=G.vertexConnectivity ∧ z∈T ∧ G.degree z<G.secondSmallestDegree ∧ ¬(G.induce {v : V | v∉T}).Connected) → d=G.secondSmallestDegree-G.minDegree) →
    (¬(∃ (T : Finset V) (z : V), T.card=G.vertexConnectivity ∧ z∈T ∧ G.degree z<G.secondSmallestDegree ∧ ¬(G.induce {v : V | v∉T}).Connected) → d=0) →
    let k : ℤ := G.secondSmallestDegree
    let s : ℤ := G.vertexConnectivity
    let n : ℤ := Fintype.card V
    (s+1)*(k-s+2)-1≤n ∧ (3*s<2*(k-d-1) → 2*s≤k-2*d-2 → 4*n<k*(k-1) →
    (s+2)*(k-d-s+1)-1≤n)

/-- The separator estimates exclude graphs satisfying both linked-cycle order bounds in the remaining degree range. -/
def H4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, G.distEven x ≤ 1 + G.secondSmallestDegree) →
    26≤G.secondSmallestDegree → 5≤G.vertexConnectivity → 3*G.vertexConnectivity<G.secondSmallestDegree → (∀ d : ℕ, ((∃ (T : Finset V) (z : V), T.card=G.vertexConnectivity ∧ z∈T ∧ G.degree z<G.secondSmallestDegree ∧ ¬(G.induce {v : V | v∉T}).Connected) → d=G.secondSmallestDegree-G.minDegree) →
    (¬(∃ (T : Finset V) (z : V), T.card=G.vertexConnectivity ∧ z∈T ∧ G.degree z<G.secondSmallestDegree ∧ ¬(G.induce {v : V | v∉T}).Connected) → d=0) →
    let k : ℤ := G.secondSmallestDegree
    let s : ℤ := G.vertexConnectivity
    let n : ℤ := Fintype.card V
    (s+1)*(k-s+2)-1≤n ∧ (3*s<2*(k-d-1) → 2*s≤k-2*d-2 → 4*n<k*(k-1) →
    (s+2)*(k-d-s+1)-1≤n)) → ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → H3 → H4 → OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro finite proportional bounds contradiction V _ _ _ G _ hc cap k s floor
  by_cases low : G.secondSmallestDegree≤25
  · exact finite G hc cap k low s floor
  by_cases ratio : G.secondSmallestDegree≤3*G.vertexConnectivity
  · exact proportional G hc cap (by omega) ratio
  by_contra bad
  exact bad (contradiction G hc cap (by omega) s (by omega) (bounds G hc cap (by omega) s (by omega) bad))

end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
