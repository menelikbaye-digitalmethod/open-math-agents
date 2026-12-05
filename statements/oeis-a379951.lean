import Mathlib

/-!
# OEIS A379951: equal-sum splittings of divisors (with an extra 1) of odd abundant numbers with odd abundance

Source: https://oeis.org/A379951
Credit: Sudharsan Rajendiran

A379951(n) = A379504(A156942(n)). Here A156942 lists the odd abundant numbers whose abundance
`sigma(m) - 2m` is odd, and A379504(n) is the number of ways of partitioning the divisors of `n`
into two disjoint sets with equal sum, when an extra 1-divisor is added to the divisor set and the
two 1-divisors are considered distinct from each other. The conjecture (Amiram Eldar and Antti
Karttunen, Jan 2025) is that `a(n) > 0` for all `n`; `main` states that `A379504(m) > 0` for every
odd abundant `m` with odd abundance.

Conventions: a part of a splitting is a subset `T` of the divisors of `n` together with a bit
`b ∈ {0, 1}` recording whether the extra 1-divisor belongs to `T`; it has the required sum when
`2 * (sum of T + b) = sigma(n) + 1`. The splittings `{part, complement}` are unordered, and each
one is counted twice by ordered parts (a part and its complement are distinct), so A379504(n) is
half the number of such parts. Abundant means `sigma(m) > 2m`, so the abundance is a natural number.
-/

namespace OMA.S_oeis_a379951

/-- A379504(n): unordered splittings of the divisors of `n` plus an extra distinct 1 into two
sets of equal sum. -/
def A379504 (n : ℕ) : ℕ :=
  ((n.divisors.powerset ×ˢ Finset.range 2).filter
    (fun p => 2 * ((∑ d ∈ p.1, d) + p.2) = (∑ d ∈ n.divisors, d) + 1)).card / 2

/-- Every odd abundant number with odd abundance has a positive value of A379504. -/
theorem main : ∀ m : ℕ, Odd m → 2 * m < (∑ d ∈ m.divisors, d) →
    Odd ((∑ d ∈ m.divisors, d) - 2 * m) → 0 < A379504 m := by
  sorry

end OMA.S_oeis_a379951
