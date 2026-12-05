import Mathlib

/-!
# OEIS A274721: least k such that A051903(k^2+1) = n

Source: https://oeis.org/A274721
Credit: Sudharsan Rajendiran

A274721(n) (offset 1) is the least `k` such that the largest exponent of a prime in the
factorization of `k^2 + 1` (A051903) is `n`. The entry conjectures that for each `n > 1`,
`a(n) = A034939(n)` or `a(n) = 5^n - A034939(n)`, where A034939(n) is the smallest number `k` such
that `5^n` divides `k^2 + 1`.

Conventions: the largest prime exponent of `m` is `m.primeFactors.sup m.factorization` (equal to
`0` for `m = 1`, as A051903(1) = 0); `k` ranges over the natural numbers (including `0`). Least
elements are taken with `sInf` (each set is nonempty, e.g. by Hensel lifting of square roots of
`-1` modulo `5^n`). The subtraction `5^n - A034939(n)` is in `ℕ`, where `A034939(n) < 5^n`.
-/

namespace OMA.S_oeis_a274721

/-- A051903(m): the largest exponent in the prime factorization of `m` (`0` for `m = 1`). -/
def maxExp (m : ℕ) : ℕ := m.primeFactors.sup m.factorization

/-- A274721(n): the least `k` such that `maxExp (k^2 + 1) = n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | maxExp (k ^ 2 + 1) = n}

/-- A034939(n): the smallest `k` such that `5^n` divides `k^2 + 1`. -/
noncomputable def A034939 (n : ℕ) : ℕ := sInf {k : ℕ | 5 ^ n ∣ k ^ 2 + 1}

theorem main : ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5 ^ n - A034939 n := by
  sorry

end OMA.S_oeis_a274721
