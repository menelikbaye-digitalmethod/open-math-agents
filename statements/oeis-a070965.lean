import Mathlib

/-!
# OEIS A070965: a Möbius-weighted divisor recursion takes every integer value

Source: https://oeis.org/A070965 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(1) = 1; a(n+1) = sum{k|n} a(k) * mu(k), where the sum is over the
positive divisors, k, of n; and mu(k) is the Moebius function (offset 1, data
1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, -1, ...).

Conjecture (W. Edwin Clark, Aug 20 2004): all integers are present.

Formalization notes:
* `a 0 = 0` is a filler value outside the offset; the conjecture quantifies
  over n ≥ 1 only.
* `a (m + 2)` is a(n+1) for n = m + 1 ≥ 1; every divisor k of n satisfies
  k ≤ n, so the recursion is well founded.
* "All integers are present": every z : ℤ equals a(n) for some n ≥ 1.
-/

namespace OMA.S_oeis_a070965

open ArithmeticFunction

/-- A070965(n) for n ≥ 1 (with the filler value a 0 = 0). -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | m + 2 => ∑ k ∈ (m + 1).divisors.attach, a k.1 * moebius k.1
decreasing_by
  have := Nat.divisor_le k.2
  omega

/-- Every integer is a term of A070965. -/
theorem main : ∀ z : ℤ, ∃ n : ℕ, 1 ≤ n ∧ a n = z := by
  sorry

end OMA.S_oeis_a070965
