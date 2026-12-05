import Mathlib

/-!
# Laplace spectra of 'half' grid graph

Source: https://mathoverflow.net/questions/330448
Credit: @xor2k

The post (plain text of the posing sentences):

  'Now consider the graph S_n as the graph resulting from G_nn by deleting the diagonal
  vertices labeled by 1, n+2, 2n+3, ..., n*n. The graph S_n has two connected components.
  As both connected components are the same, I will call the connected component again S_n.
  I am now interested in the spectrum of S_n. [...] In particular I want to know the behavior
  of the first nonzero eigenvalue in function of n (exponential vs. polynomial decrease?).
  [...] My guess for the smallest nonzero Laplacian eigenvalue of S_n would be
  4 sin^2(pi / (2n)).'

Here `G_nn` is the `n x n` grid graph, the Cartesian product of two paths on `n` vertices, and
the Laplacian is `L = D - A` (degree matrix minus adjacency matrix), as the post defines it.

What is stated: the guess, as an exact value. For every `n ≥ 3` the number `4 sin^2(pi / (2n))`
is the least element of the set of nonzero eigenvalues of the Laplacian matrix of `S_n`.
This also answers the question on the behavior of the first nonzero eigenvalue (it decreases
polynomially, like `pi^2 / n^2`).

Reading choices.
* `S_n` is the component above the diagonal: the subgraph of the grid `P_n □ P_n` induced on
  the pairs `(x, y)` with `x < y` (coordinates in `Fin n`). The other component is its mirror
  image under swapping the coordinates, so the choice does not matter. It has `n (n - 1) / 2`
  vertices.
* A real number `t` is an eigenvalue when `L v = t v` for some nonzero real vector `v`.
* `n ≥ 3`: for `n = 2` the graph `S_2` is a single vertex and has no nonzero eigenvalue
  (for `n ≤ 1` it is empty), so the guess only makes sense from `n = 3` on. For `n = 3` the
  graph is a path on three vertices with eigenvalues `0, 1, 3` and `4 sin^2(pi / 6) = 1`.
* Not stated: the open-ended request for an analytic form of the whole spectrum, and the
  remark on the three-dimensional generalization, which the post reports only as a numerical
  observation for small `n` next to the main problem.

Numeric check: the second smallest Laplacian eigenvalue of this graph agrees with
`4 sin^2(pi / (2n))` to machine precision for `n = 3, ..., 15`.

Status of the source: the post is unanswered in the data dump available (which ends in
April 2024); no answer was accepted and later answers were not available. The graph `S_n` is
the configuration graph of two indistinguishable particles on a path (symmetric exclusion
process), so the claim is also an instance of the spectral gap theorem conjectured by Aldous
and proved by Caputo, Liggett and Richthammer (2010); the post does not mention this.
-/

namespace OMA.S_mo_330448

open Matrix

/-- The staircase graph `S_n` of the post: the part of the `n x n` grid graph strictly above
the diagonal, that is the subgraph of `P_n □ P_n` induced on the pairs `(x, y)` with `x < y`. -/
def staircase (n : ℕ) : SimpleGraph {p : Fin n × Fin n // p.1 < p.2} :=
  ((SimpleGraph.pathGraph n) □ (SimpleGraph.pathGraph n)).induce {p : Fin n × Fin n | p.1 < p.2}

open Classical in
/-- For `n ≥ 3`, the smallest nonzero eigenvalue of the Laplacian matrix of `S_n` is
`4 sin^2(pi / (2n))`. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ v : {p : Fin n × Fin n // p.1 < p.2} → ℝ,
        v ≠ 0 ∧ (staircase n).lapMatrix ℝ *ᵥ v = t • v}
      (4 * Real.sin (Real.pi / (2 * (n : ℝ))) ^ 2) := by
  sorry

end OMA.S_mo_330448
