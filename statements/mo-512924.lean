import Mathlib

namespace OMA.S_mo_512924

open Module Filter SimpleGraph
open scoped Topology

/-- The adjacency operator acting on vertex functions over the chosen field. -/
noncomputable def adjacency (K : Type*) [Field K] {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Module.End K (V → K) := by
  classical exact (G.adjMatrix K).mulVecLin

/-- Connected regular Ramanujan graphs, allowing the trivial negative eigenvalue
of a bipartite graph. The parameter is the degree minus one. -/
def Ramanujan (p : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := by
  classical exact G.Connected ∧ G.IsRegularOfDegree (p + 1) ∧
    ∀ μ : ℝ, (adjacency ℝ G).HasEigenvalue μ →
      |μ| = (p : ℝ) + 1 ∨ |μ| ≤ 2 * Real.sqrt p

noncomputable def nullity (p : ℕ) [Fact p.Prime] {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ :=
  finrank (ZMod p) (LinearMap.ker (adjacency (ZMod p) G))

/-- A uniform finite bound, its asymptotic density consequence, and connected
Ramanujan examples of zero nullity and of equality in the finite bound. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V), Ramanujan p G →
      p * nullity p G ≤ (p - 1) * Fintype.card V + 2) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      Ramanujan p G → (nullity p G : ℝ) / n ≤ 1 - 1 / (p : ℝ) + ε) ∧
    (Ramanujan p (completeGraph (Fin (p + 2))) ∧
      nullity p (completeGraph (Fin (p + 2))) = 0) ∧
    (Ramanujan p (completeBipartiteGraph (Fin (p + 1)) (Fin (p + 1))) ∧
      nullity p (completeBipartiteGraph (Fin (p + 1)) (Fin (p + 1))) = 2 * p) := by sorry

end OMA.S_mo_512924
