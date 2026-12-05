import Mathlib

/-!
# Pinned positions in the overlap counting lemma

Source: https://arxiv.org/abs/2609.20422 (Shirshendu Chatterjee, Partha S. Dey, Daecheol Kim,
Inhomogeneous Long-Range First-Passage Percolation in a Random Vertex Environment, inequality
(eq:pinned-count) in the proof of Lemma [Overlap counting], label lem:overlap)

> Let M ⊆ [k] be the set of shared positions, |M| = m. If z′_{i−1} = z_{i−1} and z′_i = z_i for
> every i ∈ M, then the indices in P(M) := ⋃_{i∈M} {i−1, i} are pinned, and the remaining internal
> coordinates of π′ are free, each ranging over at most max_i |A_i| values. The number of free
> internal coordinates is (k−1) − |P(M) ∩ [1, k−1]|, so it suffices to show
> |P(M) ∩ [1, k−1]| ≥ m whenever 1 ≤ m ≤ k−1.

What is stated: the displayed inequality (the counting step of the proof of the lemma, where
k ≥ 2 as in the lemma): for every set M ⊆ [k] = {1, …, k} with 1 ≤ |M| ≤ k − 1, the set
P(M) = ⋃_{i ∈ M} {i − 1, i} satisfies |P(M) ∩ [1, k − 1]| ≥ |M|. The path-counting bound of the
lemma itself, which this inequality is used to prove, is not stated here.

Conventions: [k] is `Finset.Icc 1 k` and [1, k − 1] is `Finset.Icc 1 (k - 1)` in `ℕ`; M is a
`Finset ℕ` with `M ⊆ Finset.Icc 1 k`, so `i - 1` is the usual predecessor for i ∈ M (i ≥ 1);
P(M) is `M.biUnion fun i => {i - 1, i}`; |·| is `Finset.card`.
-/

namespace OMA.S_arxiv_2609_20422

theorem main : ∀ k : ℕ, 2 ≤ k → ∀ M : Finset ℕ, M ⊆ Finset.Icc 1 k → 1 ≤ M.card →
    M.card ≤ k - 1 →
    M.card ≤ ((M.biUnion fun i => ({i - 1, i} : Finset ℕ)) ∩ Finset.Icc 1 (k - 1)).card := by
  sorry

end OMA.S_arxiv_2609_20422
