import Mathlib

/-!
# Do prime pairs inbetween and equidistant from adjacent integer powers cover all the prime numbers?

Source: https://mathoverflow.net/questions/359936
Credit: @JeremyDevs

Question (MathOverflow 359936, 2020). Is it true that every odd prime number is a member of one
or more pairs of primes `(p_1, p_2)` such that `p_1` and `p_2` are in between and equidistant
from two adjacent powers of some number `n`, i.e. `0 < p_1 - n^m = n^{m+1} - p_2` for some
positive integers `n, m`? For example `73` is a member of the pair `(73, 179)`, where
`73 - 6^2 = 6^3 - 179`.

`main` states the affirmative answer.

Conventions:
* For the given odd prime `p` the other member of the pair is a prime `q`; "in between" is
  `n^m < p < n^(m+1)` and "equidistant" is `p + q = n^m + n^(m+1)` (then `q` also lies strictly
  between the two powers). The condition is symmetric in `p` and `q`, so it covers `p` being
  either member of the pair.
-/

namespace OMA.S_mo_359936

/-- Every odd prime `p` lies strictly between adjacent powers `n^m < p < n^(m+1)` such that the
mirror image `n^m + n^(m+1) - p` is also prime. -/
theorem main : ∀ p : ℕ, p.Prime → Odd p → ∃ n m q : ℕ, 0 < n ∧ 0 < m ∧ q.Prime ∧
    n ^ m < p ∧ p < n ^ (m + 1) ∧ p + q = n ^ m + n ^ (m + 1) := by
  sorry

end OMA.S_mo_359936
