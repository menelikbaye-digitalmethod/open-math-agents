import Mathlib

/-!
# A spherical code of size 2(d - 1) in dimension d with inner products 1/3 and -1/3

Source: https://arxiv.org/abs/2311.17734, Example 2.2 (Saba Lepsveridze, Aleksandre Saatashvili
and Yufei Zhao, "Uniacute spherical codes")

For a set L of reals, a spherical L-code is a set of unit vectors in ℝ^d all of whose pairwise
inner products (between distinct vectors) lie in L. Example 2.2 of the paper constructs, for
every d ≥ 2, a spherical {1/3, -1/3}-code of size 2(d - 1) in ℝ^d: it writes down a positive
semidefinite matrix of rank at most d with ones on the diagonal and all other entries equal to
1/3 or -1/3 (one third of the all-ones matrix plus two thirds of a block-diagonal matrix with
d - 1 blocks [[1, -1], [-1, 1]]), which is the Gram matrix of such a code.

Modelling notes: ℝ^d is `EuclideanSpace ℝ (Fin d)` and the code is a `Finset` of vectors, so
that its size is `Finset.card`. Only the existence of the code, as constructed in the example,
is stated; the theorem of Lemmens and Seidel quoted next to it (that 2(d - 1) is the largest
possible size for all large d) is not part of this statement.
-/

namespace OMA.S_arxiv_2311_17734

theorem main : ∀ d : ℕ, 2 ≤ d →
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = 2 * (d - 1) ∧
      (∀ x ∈ S, ‖x‖ = 1) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → inner ℝ x y = 1 / 3 ∨ inner ℝ x y = -1 / 3 := by
  sorry

end OMA.S_arxiv_2311_17734
