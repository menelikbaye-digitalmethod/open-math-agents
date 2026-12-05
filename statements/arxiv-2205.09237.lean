import Mathlib

namespace OMA.S_arxiv_2205_09237

/-- A graph with its vertex type, so that the clique graph operation can
change the vertex type at each iteration. -/
structure Graph where
  Vertex : Type
  graph : SimpleGraph Vertex

/-- A clique in the iteration is a maximal nonempty complete vertex set. -/
def Clique (G : Graph) :=
  {S : Set G.Vertex // S.Nonempty ∧ G.graph.IsClique S ∧
    ∀ T : Set G.Vertex, S ⊆ T → G.graph.IsClique T → T = S}

def cliqueGraph (G : Graph) : Graph where
  Vertex := Clique G
  graph := {
    Adj := fun A B => A ≠ B ∧ (A.val ∩ B.val).Nonempty
    symm := by
      constructor
      rintro A B ⟨hne, x, hxA, hxB⟩
      exact ⟨hne.symm, x, hxB, hxA⟩
    loopless := by
      constructor
      intro A h
      exact h.1 rfl }

def iterateClique (G : Graph) : ℕ → Graph
  | 0 => G
  | n + 1 => cliqueGraph (iterateClique G n)

def IsHelly (G : Graph) : Prop :=
  ∀ family : Set (Clique G), family.Nonempty →
    (∀ A ∈ family, ∀ B ∈ family, (A.val ∩ B.val).Nonempty) →
      ∃ v : G.Vertex, ∀ A ∈ family, v ∈ A.val

/-- The geometric realization of the clique complex, in barycentric
coordinates. The original graph and every iterate have finite vertex sets. -/
def Realization (G : Graph) :=
  {x : G.Vertex → ℝ // (∀ v, 0 ≤ x v) ∧ HasSum x 1 ∧
    G.graph.IsClique {v | 0 < x v}}

instance (G : Graph) : TopologicalSpace (Realization G) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- Islas-Gómez and Villarroel-Flores's conjecture that a graph with a Helly
clique-graph iterate is homotopy `K`-permanent.
Source: https://arxiv.org/html/2205.09237 -/
theorem main :
    ∀ (G : Graph), Finite G.Vertex →
      (∃ m : ℕ, 1 ≤ m ∧ IsHelly (iterateClique G m)) →
      ∀ n : ℕ, 1 ≤ n →
        Nonempty (ContinuousMap.HomotopyEquiv (Realization G) (Realization (iterateClique G n))) := by
  sorry

end OMA.S_arxiv_2205_09237
