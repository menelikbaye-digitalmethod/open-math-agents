import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Graph to Bipartite conversion preserving number of perfect matchings

Source: https://mathoverflow.net/questions/279690 (2017).
Credit: @yhay81

The question asks for a polynomial-time conversion of a graph into a balanced bipartite graph
with the same number of perfect matchings. In the comments, Colin McQuillan suggests that "for
every non-negative integer `k`, there exists a bipartite graph with not too many vertices and
exactly `k` perfect matchings (although I don't immediately see the construction)", and Timothy
Chow asks whether a balanced bipartite graph with 1249180293809121 perfect matchings is known
to exist.

That comment's claim is stated here, with `k + 1` vertices on each side as the meaning of "not
too many": for every `k : ℕ` there is a balanced bipartite graph with `n ≤ k + 1` vertices on
each side and exactly `k` perfect matchings. The graph is given by its biadjacency relation
`R : Fin n → Fin n → Bool` (left vertex `i` is joined to right vertex `j` when `R i j`), and a
perfect matching is a bijection `σ` of `Fin n` with every pair `(i, σ i)` an edge; so the count is
the permanent of the `0`-`1` biadjacency matrix.

Not stated here: the conversion asked in the question (with or without the time bound), which the
thread leaves open.
-/

namespace OMA.S_mo_279690

/-- For every `k` there is a balanced bipartite graph with at most `k + 1` vertices on each side
and exactly `k` perfect matchings. -/
theorem main :
    ∀ k : ℕ, ∃ n : ℕ, n ≤ k + 1 ∧ ∃ R : Fin n → Fin n → Bool,
      Fintype.card {σ : Equiv.Perm (Fin n) // ∀ i, R i (σ i) = true} = k := by
  sorry

end OMA.S_mo_279690
