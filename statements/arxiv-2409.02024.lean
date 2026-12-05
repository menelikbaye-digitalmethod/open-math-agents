import Mathlib

/-!
# Heineman's Vandermondian identity (exponents 0, 1, ..., n-2, n)

Source: https://arxiv.org/abs/2409.02024 (I. A. Cooper, N. C. Snaith, Moments of characteristic
polynomials and their derivatives for SO(2N) and USp(2N) and their application to one-level density in
families of elliptic curve L-functions; the displayed identity in the subsection on evaluating
J^{SO(2N)}, quoted there from Theorem I of E. R. Heineman, Generalized Vandermonde determinants, 1929)

> Theorem I of [Heineman] tells us that
> | 1 1 ... 1 ; x_1 x_2 ... x_n ; x_1^2 ... x_n^2 ; ... ; x_1^{n−2} ... x_n^{n−2} ; x_1^n ... x_n^n |
>   = (x_1 + x_2 + ... + x_n) | 1 1 ... 1 ; x_1 ... x_n ; ... ; x_1^{n−2} ... x_n^{n−2} ;
>     x_1^{n−1} ... x_n^{n−1} |

What is stated: exactly this determinant identity, which the paper quotes from Heineman and uses to
evaluate J^{SO(2N)} (it is an auxiliary identity used in the paper, not the paper's conjecture on
non-integer exponents). The determinant of the n × n matrix whose rows are the powers 0, 1, ..., n−2
and n of x_1, ..., x_n equals (x_1 + ... + x_n) times the Vandermonde determinant. It is stated for
entries in an arbitrary commutative ring, which contains the complex case of the paper.

Conventions: the paper's n ≥ 1 is `n + 1` here, with indices in `Fin (n + 1)`; row `i` (0-based) carries
the exponent `i`, except the last row `Fin.last n`, which carries the exponent `n + 1` on the left-hand
side. The right-hand determinant is the transpose of `Matrix.vandermonde x`.
-/

namespace OMA.S_arxiv_2409_02024

theorem main : ∀ (R : Type) [CommRing R] (n : ℕ) (x : Fin (n + 1) → R),
    Matrix.det (Matrix.of fun i j : Fin (n + 1) =>
        x j ^ (if i = Fin.last n then n + 1 else (i : ℕ))) =
      (∑ j, x j) * Matrix.det (Matrix.of fun i j : Fin (n + 1) => x j ^ (i : ℕ)) := by
  sorry

end OMA.S_arxiv_2409_02024
