import Mathlib

/-!
# Galerkin coarsening of a Toeplitz block: the 1-4-6-4-1 formula

Source: https://arxiv.org/abs/2202.11288, Lemma 1, the formulas for the Toeplitz block
(Minghua Chen, Rongjun Cao and Stefano Serra-Capizzano, "Fast algebraic multigrid for
block-structured dense and Toeplitz-like-plus-Cross systems arising from nonlocal diffusion
problems")

Section 3.1 of the paper fixes the grid transfer operators: the restriction from a fine grid with
2n + 1 points to a coarse grid with n points is one quarter of the matrix whose row i (counting
from 1) has the entries 1, 2, 1 in the columns 2i - 1, 2i, 2i + 1, and the prolongation is twice
its transpose. The coarse matrix is the Galerkin product (restriction) * (fine matrix) *
(prolongation), equations (14) and (18).

In Section 3.2 the fine matrix (19) has a leading square block which is a Toeplitz matrix with
entries a_{j-i}. Lemma 1 says that the leading block of the coarse matrix (20) is again Toeplitz,
and that its coefficients b satisfy

  8 b_d = a_{2d-2} + 4 a_{2d-1} + 6 a_{2d} + 4 a_{2d+1} + a_{2d+2}

(the paper displays this separately for d = 0, d = i and d = -i with i at least 1).

Modelling notes. Indices are counted from 0, so row i of the restriction has its entries in the
columns 2i, 2i + 1, 2i + 2. The fine matrix M is an arbitrary real matrix of size 2n + 1 whose
leading block of size N is Toeplitz with coefficients a : ℤ → ℝ; nothing is assumed about the
other entries (the remaining blocks and the Cross part of the paper). The conclusion is for all
coarse indices i, j whose three fine columns lie in the leading block, that is 2i + 2 < N and
2j + 2 < N. In the paper N = n = N_k = 2^k - 1, and these are exactly the indices of the leading
coarse block of size (N_k - 1) / 2. The second half of Lemma 1, the formulas for the Cross part
(the vectors p, q, xi, zeta and the number o), is not stated here.
-/

namespace OMA.S_arxiv_2202_11288

/-- The restriction operator of Section 3.1, from 2n + 1 fine points to n coarse points: one
quarter of the stencil 1, 2, 1 placed in the columns 2i, 2i + 1, 2i + 2 of row i (from 0). -/
noncomputable def restriction (n : ℕ) : Matrix (Fin n) (Fin (2 * n + 1)) ℝ :=
  fun i p =>
    if p.val = 2 * i.val then 1 / 4
    else if p.val = 2 * i.val + 1 then 1 / 2
    else if p.val = 2 * i.val + 2 then 1 / 4
    else 0

/-- The prolongation operator of Section 3.1: twice the transpose of the restriction. -/
noncomputable def prolongation (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin n) ℝ :=
  (2 : ℝ) • (restriction n).transpose

/-- The Galerkin coarse matrix of equations (14) and (18). -/
noncomputable def galerkin (n : ℕ) (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  restriction n * M * prolongation n

theorem main : ∀ (n N : ℕ) (a : ℤ → ℝ) (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ),
    (∀ p q : Fin (2 * n + 1), p.val < N → q.val < N → M p q = a ((q.val : ℤ) - (p.val : ℤ))) →
    ∀ i j : Fin n, 2 * i.val + 2 < N → 2 * j.val + 2 < N →
      8 * galerkin n M i j =
        a (2 * ((j.val : ℤ) - (i.val : ℤ)) - 2) + 4 * a (2 * ((j.val : ℤ) - (i.val : ℤ)) - 1)
          + 6 * a (2 * ((j.val : ℤ) - (i.val : ℤ)))
          + 4 * a (2 * ((j.val : ℤ) - (i.val : ℤ)) + 1) + a (2 * ((j.val : ℤ) - (i.val : ℤ)) + 2) := by
  sorry

end OMA.S_arxiv_2202_11288
