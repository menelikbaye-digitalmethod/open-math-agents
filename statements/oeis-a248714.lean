import Mathlib

/-!
# OEIS A248714: distance from the square of a primorial to the next prime

Source: https://oeis.org/A248714
Credit: Sudharsan Rajendiran

A248714(n) = `p - prime(n)#^2`, where `prime(n)#` is the product of the first `n` primes and `p` is
the smallest prime greater than `prime(n)#^2 + 1`. Werner D. Sand conjectured (October 2014), by
analogy with Fortune's conjecture (A005235), that all `a(n)` are prime. We state this for all
`n ≥ 1` (the offset is 1).

The same comment also asserts the analogue for `p - k * prime(n)#` with `p` the smallest prime
greater than `k * prime(n)# + 1` for every natural `k`; this is false (for `n = 1`, `k = 44` the
smallest prime above 89 is 97 and 97 - 88 = 9), so it is not included.

Conventions: `prime(j+1) = Nat.nth Nat.Prime j`, so `P 1 = 2`; the next prime is an `sInf` over
`ℕ` (the set is nonempty by the infinitude of primes).
-/

namespace OMA.S_oeis_a248714

/-- The primorial `prime(n)#`, the product of the first `n` primes. -/
noncomputable def P (n : ℕ) : ℕ := ∏ j ∈ Finset.range n, Nat.nth Nat.Prime j

/-- A248714(n): the smallest prime greater than `P n ^ 2 + 1`, minus `P n ^ 2`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {p | p.Prime ∧ P n ^ 2 + 1 < p} - P n ^ 2

theorem main : ∀ n : ℕ, 1 ≤ n → (a n).Prime := by
  sorry

end OMA.S_oeis_a248714
