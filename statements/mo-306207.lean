import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card

/-!
# Local-Global Principle in Graph Spectrum

Source: https://mathoverflow.net/questions/306207
Credit: @yhay81

The question fixes an `n`-vertex `d`-regular graph `G` with adjacency matrix `A` and says, as an
example of global information carried by the spectrum: "the number of cycles in `G` of length
`k` is `Tr(A^k)`, which is the `k`-th power sum of the eigenvalues".

That sentence is stated here as written, for lengths `k ≥ 3` (a cycle has at least three
edges): for every `d`-regular graph on `Fin n` and every `k ≥ 3`, the number of cycles of length
`k` equals `Tr(A^k)`. Cycles are counted as Mathlib's `Walk.IsCycle` closed walks, once for
each starting vertex and direction (this is the count that equals `Tr(A^3)` for `k = 3`).

Not stated here: the question's questions on eigenvectors and on local and global changes of a
graph. (`Tr(A^k)` counts closed walks of length `k`, which is presumably what was meant.)
-/

namespace OMA.S_mo_306207

/-- The number of cycles of length `k` in `G`, counted once for each starting vertex and
direction. -/
noncomputable def cycleCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  ∑ v, {w : G.Walk v v | w.IsCycle ∧ w.length = k}.ncard

/-- The source's sentence: in a `d`-regular graph the number of cycles of length `k` is
`Tr(A^k)`. -/
theorem main :
    ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree d →
      ∀ k : ℕ, 3 ≤ k → (cycleCount G k : ℤ) = Matrix.trace (G.adjMatrix ℤ ^ k) := by
  sorry

end OMA.S_mo_306207
