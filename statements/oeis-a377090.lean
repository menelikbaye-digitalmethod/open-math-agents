import Mathlib

/-!
# OEIS A377090: Least unused integer (in absolute value) at a prime distance from the previous term

Source: https://oeis.org/A377090
Credit: Sudharsan Rajendiran

A377090 (offset 0): `a(0) = 0`; thereafter, for `n > 0`, `a(n)` is the least integer (in absolute
value) not yet in the sequence such that the absolute difference between `a(n-1)` and `a(n)` is a
prime number; in case of a tie, preference is given to the positive value (data: 0, 2, -1, 1, -2,
3, -4, ...). N. J. A. Sloane conjectured that the sequence contains every integer; it is also
conjectured (verified up to `n = 10^5`) that `||a(n)| - n/2| < 2 log(n+2)` for all `n`.

Conventions: the integers are ordered by preference via the enumeration `u 0 = 0`, `u 1 = 1`,
`u 2 = -1`, `u 3 = 2`, `u 4 = -2`, ... (`u r = (r+1)/2` for odd `r`, `-(r/2)` for even `r`), and
the next term is `u` of the least admissible index. The admissible set is always nonempty
(`a(n-1) + p` for all large primes `p`). `terms k` lists `a(0), ..., a(k)`, newest first. `log` is
the natural logarithm. The weaker `O(log n)` form of the second conjecture is implied by the
explicit bound and is not stated separately.
-/

namespace OMA.S_oeis_a377090

/-- The enumeration `0, 1, -1, 2, -2, ...` of `ℤ` in order of preference. -/
def u (r : ℕ) : ℤ := if r % 2 = 1 then ((r + 1) / 2 : ℕ) else -((r / 2 : ℕ) : ℤ)

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℤ) : ℤ :=
  u (sInf {r : ℕ | u r ∉ l ∧ (Int.natAbs (u r - l.getD 0 0)).Prime})

/-- The first `k + 1` terms of A377090, newest first. -/
noncomputable def terms : ℕ → List ℤ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A377090(n). -/
noncomputable def a (n : ℕ) : ℤ := (terms n).reverse.getD n 0

theorem main : (∀ z : ℤ, ∃ n : ℕ, a n = z) ∧
    ∀ n : ℕ, |(|(a n : ℝ)| - (n : ℝ) / 2)| < 2 * Real.log (n + 2) := by
  sorry

end OMA.S_oeis_a377090
