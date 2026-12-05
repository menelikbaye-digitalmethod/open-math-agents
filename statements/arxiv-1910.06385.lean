import Mathlib

/-!
# Five-cycle decompositions of complete tripartite graphs

Source: https://arxiv.org/abs/1910.06385, Proposition 4.1: the complete tripartite
graphs K(9,13,19) and K(11,13,23), and all their multiples K(9k,13k,19k) and
K(11k,13k,23k), have decompositions into 5-cycles.

The complete tripartite graph with parts of sizes a, b, c has vertex set
Fin (a + b + c); the first a vertices form part 0, the next b form part 1 and the
last c form part 2, and two vertices are adjacent exactly when their parts differ.

A decomposition into 5-cycles is a finite family of 5-cycles of the graph, each
given by an injective cyclic sequence of five vertices with consecutive vertices
adjacent, such that every edge of the graph is a side of exactly one cycle of the
family (at exactly one position of it).
-/

namespace OMA.S_arxiv_1910_06385

/-- The part (0, 1 or 2) of a vertex of the complete tripartite graph. -/
def part (a b c : ℕ) (v : Fin (a + b + c)) : Fin 3 :=
  if v.val < a then 0 else if v.val < a + b then 1 else 2

/-- The complete tripartite graph with parts of sizes a, b, c. -/
def tripartite (a b c : ℕ) : SimpleGraph (Fin (a + b + c)) where
  Adj u v := part a b c u ≠ part a b c v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- The edge set of G is partitioned into the edge sets of a finite family of 5-cycles. -/
def HasC5Decomposition {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (cyc : ι → Fin 5 → V),
    (∀ i, Function.Injective (cyc i)) ∧
    (∀ i m, G.Adj (cyc i m) (cyc i (m + 1))) ∧
    ∀ u v, G.Adj u v → ∃! p : ι × Fin 5, s(cyc p.1 p.2, cyc p.1 (p.2 + 1)) = s(u, v)

/-- Proposition 4.1: for every positive integer k, the complete tripartite graphs
K(9k,13k,19k) and K(11k,13k,23k) decompose into 5-cycles. -/
theorem main : ∀ k : ℕ, 0 < k →
    HasC5Decomposition (tripartite (9 * k) (13 * k) (19 * k)) ∧
    HasC5Decomposition (tripartite (11 * k) (13 * k) (23 * k)) := by sorry

end OMA.S_arxiv_1910_06385
