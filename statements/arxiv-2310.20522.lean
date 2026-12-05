import Mathlib

namespace OMA.S_arxiv_2310_20522

/-- A class of labelled finite simple graphs, indexed by the vertex count. -/
abbrev GraphClass := ∀ n : ℕ, Set (SimpleGraph (Fin n))

/-- Taking an induced subgraph along a vertex embedding preserves membership.
Embeddings between equal-sized vertex sets also give relabelling closure. -/
def IsHereditary (C : GraphClass) : Prop :=
  ∀ (m n : ℕ) (f : Fin m ↪ Fin n) (G : SimpleGraph (Fin n)),
    G ∈ C n → G.comap f ∈ C m

/-- A single constant bounds the number of labelled graphs by `n! * c^n`. -/
def IsSmall (C : GraphClass) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ((C n).ncard : ℝ) ≤ (n.factorial : ℝ) * c ^ n

/-- The decoder is shared by all graphs in the class. It takes only the two
labels, whose lengths are bounded by a constant times `1 + log₂ n`. -/
def HasLogarithmicLabels (C : GraphClass) : Prop :=
  ∃ (k : ℕ) (decode : List Bool → List Bool → Bool),
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G ∈ C n →
      ∃ label : Fin n → List Bool,
        (∀ v, (label v).length ≤ k * (1 + Nat.log 2 n)) ∧
        (∀ u v, u ≠ v → (G.Adj u v ↔ decode (label u) (label v) = true))

/-- Conjecture 1.7 (Small Implicit Graph Conjecture), in its logarithmic
adjacency-labelling formulation made explicit in subsequent work.
Sources: https://arxiv.org/html/2310.20522 and https://arxiv.org/html/2409.04821 -/
theorem main :
    ∀ C : GraphClass, IsHereditary C → IsSmall C → HasLogarithmicLabels C := by
  sorry

end OMA.S_arxiv_2310_20522
