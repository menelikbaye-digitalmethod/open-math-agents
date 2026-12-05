import Mathlib

/-!
# Small k-kernels in digraphs with a spanning arborescence

Source: Tung Nguyen, Alex Scott and Paul Seymour, *Distant digraph domination*,
arXiv:2409.05039, result 1.5 (restated as 4.3). https://arxiv.org/abs/2409.05039

The abstract: Spiro asked whether, for all `k ≥ 3`, every strongly-connected digraph `G` has
a `k`-kernel of size at most about `|G|/(k + 1)`. This remains open, but the paper proves that
there is one of size at most about `|G|/(k - 1)`, as a consequence of:

1.5. For all integers `k ≥ 2`, every digraph `G` with `|G| > 1` and with a spanning
arborescence has a `k`-kernel of size at most `1 + (|G| - 2)/(k - 1)`.

## Encoding

A digraph of the paper is finite, with no loops and no parallel edges (it may have directed
cycles of length two). It is a Mathlib `Digraph` on `Fin n` with no loops; `Digraph` has no
parallel edges.

`ReachIn G m x y`: there is a directed walk with exactly `m` edges from `x` to `y`. A shortest
such walk is a directed path, so being joined by a directed path of length at most `k` is
`∃ m ≤ k, ReachIn G m x y`.

A set `X` is stable if no edge has both ends in `X`. It `k`-covers `V(G)` if every vertex is
joined from some vertex of `X` by a directed path of length at most `k` (length `0` means the
vertex is in `X`). A `k`-kernel is a stable set that `k`-covers `V(G)`.

A spanning arborescence is a spanning subdigraph whose underlying graph is a tree, with all
edges directed away from a root `r`. A digraph has one exactly when some vertex `r` reaches
every vertex by a directed walk (take a breadth-first search tree from `r`); the hypothesis is
stated in that form.

The size bound is stated in `ℚ`.
-/

namespace OMA.S_arxiv_2409_05039

/-- `ReachIn G m x y`: a directed walk with exactly `m` edges from `x` to `y`. -/
def ReachIn {n : ℕ} (G : Digraph (Fin n)) : ℕ → Fin n → Fin n → Prop
  | 0, x, y => x = y
  | m + 1, x, y => ∃ z, ReachIn G m x z ∧ G.Adj z y

/-- `X` is a `k`-kernel of `G`: stable, and every vertex is joined from `X` by a directed path
of length at most `k`. -/
def IsKKernel {n : ℕ} (G : Digraph (Fin n)) (k : ℕ) (X : Finset (Fin n)) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) ∧
  ∀ v : Fin n, ∃ x ∈ X, ∃ m ≤ k, ReachIn G m x v

/-- Result 1.5 of arXiv:2409.05039: for `k ≥ 2`, a loopless digraph with `n > 1` vertices and a
spanning arborescence has a `k`-kernel of size at most `1 + (n - 2)/(k - 1)`. -/
theorem main : ∀ n k : ℕ, 2 ≤ k → 1 < n → ∀ G : Digraph (Fin n), (∀ v, ¬ G.Adj v v) →
    (∃ r : Fin n, ∀ v : Fin n, ∃ m, ReachIn G m r v) →
    ∃ X : Finset (Fin n), IsKKernel G k X ∧
      (X.card : ℚ) ≤ 1 + ((n : ℚ) - 2) / ((k : ℚ) - 1) := by
  sorry

end OMA.S_arxiv_2409_05039
