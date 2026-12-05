import Mathlib

/-!
# A128382: the k-fold inverse Moebius transforms of Ramanujan's tau that have a zero term

Source: https://oeis.org/A128382
Credit: @kristianstoyl

A128382 (Gary W. Adamson, Feb 28 2007), offset 1: "Inverse Moebius transform operation performed 24 times on
A000594: A051731^24 * A000594." Data: 1, 0, 276, -1748, 4854, 0, -16720, 44552, -107295, 0, 534636, ...

Comment of the entry: "Conjecture: given the inverse Moebius transform operation performed any k times
(k=1,2,3,...); k=24 is the only such sequence with zeros. A weaker conjecture: "zero" occurs an infinite number
of times in A128382."

The statement is the conjunction of the two sentences of this comment.

Conventions (the set-up of the merged sister statements `oeis-a128381`, `oeis-a128391` and `oeis-a128392`,
which treat the same conjecture for other triangular matrices):
- `tau n` is Ramanujan's tau function A000594 (offset 1): the coefficient of `X ^ n` in
  `X * ∏_{1 ≤ m ≤ n} (1 - X ^ m) ^ 24`. The generating function of A000594 is `q` times the product over all
  `m ≥ 1`; the factors with `m > n` do not change the coefficients of degree at most `n`.
- `imt f n` is the inverse Moebius transform `∑_{d ∣ n} f d`, i.e. the product of the lower triangular matrix
  A051731 (`T(n,k) = 1` if `k ∣ n`, else `0`) with the column `f` indexed from 1. Its `k`-th iterate applied to
  `tau` is `A051731^k * A000594`; `k = 24` gives A128382.
- The set of the first sentence is formed by these sequences for `k = 1, 2, 3, ...`; a sequence "has zeros" when
  it has a zero term at some index `n ≥ 1` (the sequences have offset 1; at `n = 0` the divisor sum is empty).
  The first part of `main` says that exactly `k = 24` gives a sequence with a zero term.
- The second part says that the set of indices `n ≥ 1` with `A128382(n) = 0` is infinite.

Remark: the first sentence is false: for a prime `p` the term of index `p` of the `k`-th sequence is
`k + tau(p)`, and `tau(7) = -16744`, so `k = 16744` gives a zero term at `n = 7` (just as `tau(2) = -24` gives
the zero of A128382 at `n = 2`). The second sentence is not affected by this (the entry notes that A128382 is
multiplicative, and `A128382(2) = 0`).

Data check: with `tau(1..40)` computed from the product, 24 inverse Moebius transforms reproduce the 35 DATA
terms of A128382.
-/

namespace OMA.S_oeis_a128382

open PowerSeries

/-- Ramanujan's tau function (A000594): the coefficient of `X ^ n` in `X * ∏_{m ≥ 1} (1 - X ^ m) ^ 24`.
The factors with `m > n` do not change coefficients of degree at most `n`. -/
noncomputable def tau (n : ℕ) : ℤ :=
  coeff n ((X : PowerSeries ℤ) * ∏ m ∈ Finset.range n, (1 - (X : PowerSeries ℤ) ^ (m + 1)) ^ 24)

/-- The inverse Moebius transform: `imt f n = ∑_{d ∣ n} f d` (the product of the matrix A051731 with the
column `f` indexed from 1). -/
def imt (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ d ∈ n.divisors, f d

/-- Adamson's two conjectures: among k = 1, 2, 3, ... only k = 24 gives a sequence A051731^k * A000594 with a
zero term, and A128382 (the case k = 24) has infinitely many zero terms. -/
theorem main :
    (∀ k : ℕ, 1 ≤ k → ((∃ n : ℕ, 1 ≤ n ∧ (imt^[k] tau) n = 0) ↔ k = 24)) ∧
    {n : ℕ | 1 ≤ n ∧ (imt^[24] tau) n = 0}.Infinite := by
  sorry

end OMA.S_oeis_a128382
