import Mathlib

/-!
# Every polynomial is the determinant of a matrix of affine-linear forms

Source: https://arxiv.org/abs/2303.02037 (Samit Dasgupta, Ranks of matrices of logarithms of
algebraic numbers I: the theorems of Baker and Waldschmidt-Masser, Lemma 4.13, attributed there
to Valiant and used in the proof of Roy's theorem)

> Let $k$ be a commutative ring and let $P \in k[x_1, \dots, x_n]$. There exists a square matrix
> $N$ with coefficients in $k + k x_1 + \dots + k x_n$ such that $\det(N) = P$.

What is stated: exactly the lemma, for every commutative ring `k`, every number of variables `n`
and every polynomial `P`: there is a size `m` and an `m × m` matrix `N` whose every entry has the
form `a + b_1 x_1 + ... + b_n x_n` with `a, b_l ∈ k`, and `det N = P`.

Conventions: `k[x_1, ..., x_n]` is `MvPolynomial (Fin n) k` (variables `X l`, `l : Fin n`), constants
are `C a`; an entry of `k + k x_1 + ... + k x_n` is written `C a + ∑ l, C (b l) * X l`; the matrix is a
`Matrix (Fin m) (Fin m) _` and `det` is `Matrix.det`. The size `m = 0` is allowed (the empty matrix has
determinant `1`).
-/

namespace OMA.S_arxiv_2303_02037

theorem main : ∀ (k : Type) [CommRing k] (n : ℕ) (P : MvPolynomial (Fin n) k),
    ∃ (m : ℕ) (N : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) k)),
      (∀ i j, ∃ (a : k) (b : Fin n → k),
        N i j = MvPolynomial.C a + ∑ l, MvPolynomial.C (b l) * MvPolynomial.X l) ∧
      N.det = P := by
  sorry

end OMA.S_arxiv_2303_02037
