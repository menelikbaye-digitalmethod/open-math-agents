import Mathlib

/-!
# Adding perfect-matching counts

Turbo, “Sum of perfect matching construction”, MathOverflow (2021).
https://mathoverflow.net/questions/401706/sum-of-perfect-matching-construction
-/

namespace OMA.S_mo_401706

/-- A finite simple bipartite graph with its two vertex classes labeled separately. -/
structure BipartiteGraph where
  leftSize : ℕ
  rightSize : ℕ
  adj : Fin leftSize → Fin rightSize → Bool

/-- A perfect matching chooses one distinct right neighbor for each left vertex
and covers the entire right class. -/
noncomputable def matchingCount (G : BipartiteGraph) : ℕ :=
  Nat.card {σ : Fin G.leftSize ≃ Fin G.rightSize // ∀ i, G.adj i (σ i) = true}

/-- Write each class size in unary with a zero terminator, then write the
biadjacency matrix row by row. The dimensions specify the exact payload length. -/
def encodeGraph (G : BipartiteGraph) : List Bool :=
  List.replicate G.leftSize true ++ [false] ++
    List.replicate G.rightSize true ++ [false] ++
    (List.ofFn fun i => List.ofFn (G.adj i)).flatten

/-- The first graph's code determines where the second graph begins. -/
def encodePair (G : BipartiteGraph × BipartiteGraph) : List Bool :=
  encodeGraph G.1 ++ encodeGraph G.2

/-- One deterministic polynomial-time Turing machine, with finite alphabets
on all of its work stacks, constructs an output graph from the two input graphs. -/
theorem main :
    ∃ build : BipartiteGraph × BipartiteGraph → BipartiteGraph,
      (∃ machine : Turing.TM2ComputableInPolyTime encodePair encodeGraph build,
        ∀ k, Finite (machine.tm.Γ k)) ∧
      ∀ G H, matchingCount (build (G, H)) = matchingCount G + matchingCount H := by
  sorry

end OMA.S_mo_401706
