import Mathlib

/-!
# Largest zero-free powers of the primes (OEIS A259084)

Source: https://oeis.org/A259084 (CC BY-SA 4.0).
Credit: @timehub-uk

`A259084(n)` is the largest `k` such that the decimal representation of `prime(n)^k` does not
contain the digit `0`. The OEIS entry notes that these values are only conjectural: they come
from a search over exponents, and no proof is known that every larger power has a zero digit.
The first term is the classical conjecture that `2^86 = 77371252455336267181195264` is the
largest power of two without a digit `0` (compare A007377).

Formalization notes:
* `prime(n)` is the 1-indexed `n`-th prime of the OEIS, which is `Nat.nth Nat.Prime (n - 1)`.
* `k = 0` is allowed, since `prime(n)^0 = 1` has no digit `0`, so the set of zero-free exponents
  is never empty. `A259084(n) = 0` says that every positive power of `prime(n)` has a digit `0`,
  as the entry records for `prime(26) = 101`.
* `main` asserts the 74 terms of the DATA section, `n = 1, ..., 74` (the primes `2` to `373`).
  Checked numerically: each listed exponent is zero-free, and no larger exponent below `2000` is.
-/

namespace OMA.S_oeis_a259084

/-- The exponents `k` for which `prime(n)^k` has no digit `0` in base ten (for `n ≥ 1`). -/
def zeroFreeExponents (n : ℕ) : Set ℕ :=
  {k : ℕ | 0 ∉ Nat.digits 10 (Nat.nth Nat.Prime (n - 1) ^ k)}

/-- The DATA section of OEIS A259084: `A259084(1), ..., A259084(74)`. -/
def terms : List ℕ :=
  [86, 68, 58, 35, 41, 14, 27, 44, 10, 14, 16, 16, 9, 10, 8, 7, 14, 16, 14, 8, 6, 9, 4, 23, 8, 0,
    14, 10, 12, 10, 6, 14, 5, 8, 5, 13, 7, 16, 7, 17, 6, 3, 9, 9, 16, 7, 12, 11, 4, 13, 7, 16, 8,
    9, 3, 10, 4, 9, 6, 4, 5, 13, 3, 12, 7, 9, 6, 8, 4, 39, 13, 12, 10, 4]

/-- The conjecture of OEIS A259084: each listed term is the largest exponent `k` for which
`prime(n)^k` has no digit `0`. -/
theorem main :
    ∀ i : Fin terms.length, IsGreatest (zeroFreeExponents (i.val + 1)) (terms.get i) := by
  sorry

end OMA.S_oeis_a259084
