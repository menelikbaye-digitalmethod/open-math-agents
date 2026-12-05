import Mathlib

/-!
# The number of minimal forts of a graph is below Sperner's bound

Source: Paul Becker, Thomas R. Cameron, Derek Hanely, Boon Ong and Joseph P. Previte,
*On the number of minimal forts of a graph*, arXiv:2404.05963, Corollary 6.
https://arxiv.org/abs/2404.05963

The abstract states that the number of minimal forts of a graph of order at least six
is strictly less than Sperner's bound.

Corollary 6. Let `G` be a graph of order `n ≥ 6`, and let `F_G` denote the collection of
minimal forts of `G`. Then `|F_G| < binom(n, ⌊n/2⌋)`.

## Encoding

The paper's graphs are finite simple graphs; a graph of order `n` is taken on the vertex
type `Fin n` (every finite simple graph is isomorphic to one of these).

A fort of `G` (§1 of the paper) is a non-empty subset `F` of the vertices such that no
vertex outside `F` has exactly one neighbour in `F`. Having exactly one neighbour in `F` is
written `∃! u, u ∈ F ∧ G.Adj v u`, which needs no decidability instance.

A fort is minimal when every proper subset of it is not a fort (`F' ⊂ F` is strict
inclusion of finite sets).

The collection of minimal forts is a set of finite subsets of `Fin n`; its size is
`Set.ncard`, which is the ordinary cardinality because the set is finite. Sperner's bound
is `n.choose (n / 2)`, with `n / 2` natural-number division, which is `⌊n/2⌋`.
-/

namespace OMA.S_arxiv_2404_05963

/-- A fort of `G`: a non-empty vertex set `F` such that no vertex outside `F` has exactly
one neighbour in `F`. -/
def IsFort {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) : Prop :=
  F.Nonempty ∧ ∀ v, v ∉ F → ¬ ∃! u, u ∈ F ∧ G.Adj v u

/-- A minimal fort: a fort none of whose proper subsets is a fort. -/
def IsMinimalFort {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) : Prop :=
  IsFort G F ∧ ∀ F', F' ⊂ F → ¬ IsFort G F'

/-- Corollary 6 of arXiv:2404.05963: every graph of order `n ≥ 6` has strictly fewer than
`binom(n, ⌊n/2⌋)` minimal forts. -/
theorem main : ∀ n : ℕ, 6 ≤ n → ∀ G : SimpleGraph (Fin n),
    {F : Finset (Fin n) | IsMinimalFort G F}.ncard < n.choose (n / 2) := by
  sorry

end OMA.S_arxiv_2404_05963
