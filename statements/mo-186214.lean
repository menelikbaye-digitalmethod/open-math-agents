import Mathlib

/-!
# Degree of the minimal polynomial of a nonnegative matrix and distances in its graph

Source: https://mathoverflow.net/questions/186214

Let `Q` be a nonnegative real `n × n` matrix (for instance the transition matrix of a Markov
chain restricted to its transient states) and let `G` be its directed graph, with an edge
`i → j` whenever `Q i j > 0`. How is the degree `d` of the minimal polynomial of `Q` related to
natural quantities of `G` such as its diameter?

The answer: if the shortest directed walk from `i` to `j` in `G` has length `D`, then
`D + 1 ≤ d ≤ n`. In particular, for a strongly connected graph of diameter `D` one gets
`D ≤ d ≤ n`.
-/

namespace OMA.S_mo_186214

/-- `Walk Q k i j`: there is a directed walk of length `k` from `i` to `j` in the graph of `Q`,
whose edges are the pairs `(a, b)` with `0 < Q a b`. -/
def Walk {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℕ → Fin n → Fin n → Prop
  | 0, i, j => i = j
  | k + 1, i, j => ∃ l, Walk Q k i l ∧ 0 < Q l j

/-- If the shortest walk from `i` to `j` has length `D`, the minimal polynomial of `Q` has
degree at least `D + 1`, and it has degree at most `n`. -/
theorem main :
    ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ), (∀ a b, 0 ≤ Q a b) →
      ∀ (i j : Fin n) (D : ℕ), Walk Q D i j → (∀ m < D, ¬ Walk Q m i j) →
        D + 1 ≤ (minpoly ℝ Q).natDegree ∧ (minpoly ℝ Q).natDegree ≤ n := by
  sorry

end OMA.S_mo_186214
