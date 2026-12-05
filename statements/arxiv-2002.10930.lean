import Mathlib

/-!
# Bi-holes in bipartite graphs whose left degrees are at most two

Source: https://arxiv.org/abs/2002.10930 (Maria Axenovich, Jean-Sébastien Sereni,
Richard Snyder, Lea Weber, Bipartite independence number in graphs with bounded maximum
degree), Lemma 3.1, also stated in Theorem 1.3.

A subgraph of the complete bipartite graph `K_{n,n}` with parts `A, B` of size `n` is an
`n × n` bipartite graph. A bi-hole of size `k` is a pair `(X, Y)` with `X ⊆ A`, `Y ⊆ B`,
`|X| = |Y| = k`, and no edge between `X` and `Y`. `f(n, Δ)` is the largest integer `k` such
that every `n × n` bipartite graph with `deg(a) ≤ Δ` for all `a ∈ A` contains a bi-hole of
size `k`. Among its results (the abstract: we determine `f(n, 2)` exactly), the paper proves
that for every positive integer `n`, `f(n, 2) = ⌈n/2⌉ - 1`. This file states that exact value;
the asymptotic results of the paper are not formalized here.

Formalization:
* Both parts are `Fin n`; an `n × n` bipartite graph is a relation `adj : Fin n → Fin n → Prop`,
  `adj a b` meaning that `a ∈ A` and `b ∈ B` are adjacent. The degree of `a ∈ A` is the
  cardinality of `{b | adj a b}`.
* `f n Δ` is the supremum of the set of admissible `k`; this set contains `0` and is bounded
  by `n`, so its supremum is its largest element, as in the definition of `f(n, Δ)`.
* `⌈n/2⌉` is written `(n + 1) / 2` (natural number division).
-/

namespace OMA.S_arxiv_2002_10930

/-- The bipartite graph `adj` (parts `Fin n` and `Fin n`) contains a bi-hole of size `k`. -/
def HasBiHole (n : ℕ) (adj : Fin n → Fin n → Prop) (k : ℕ) : Prop :=
  ∃ X Y : Finset (Fin n), X.card = k ∧ Y.card = k ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ adj x y

/-- `f(n, Δ)`: the largest `k` such that every `n × n` bipartite graph in which every vertex
of the first part has degree at most `Δ` contains a bi-hole of size `k`. -/
noncomputable def f (n Δ : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ adj : Fin n → Fin n → Prop, (∀ a, {b | adj a b}.ncard ≤ Δ) →
    HasBiHole n adj k}

/-- **Lemma 3.1.** For every positive integer `n`, `f(n, 2) = ⌈n/2⌉ - 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → f n 2 = (n + 1) / 2 - 1 := by
  sorry

end OMA.S_arxiv_2002_10930
