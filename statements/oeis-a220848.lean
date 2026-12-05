import Mathlib

/-!
# OEIS A220848: `a(n) = Σ_{d ∣ n} Π_{d' ∣ n, d' ≤ d} d'`

Source: https://oeis.org/A220848
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

For `n ≥ 1` (offset 1), list the divisors of `n` in increasing order and add up the products of
all initial segments of that list: for every divisor `d` of `n`, take the product of the divisors
`d' ∣ n` with `d' ≤ d`, and sum over `d`. Example from the entry: the divisors of `6` are
`1, 2, 3, 6`, so `a(6) = 1 + 1·2 + 1·2·3 + 1·2·3·6 = 45`. The sequence starts
`1, 3, 4, 11, 6, 45, 8, 75, 31, 113, …`. The entry states the conjecture: the sequence is
injective (every term occurs only once), checked for the first 100000 terms.

Conventions:
* Divisors are positive divisors, Mathlib's `Nat.divisors n`.
* Injective is meant on the domain of the sequence, `n ≥ 1`.
-/

namespace OMA.S_oeis_a220848

/-- A220848: the sum over the divisors `d` of `n` of the product of the divisors of `n` that
are at most `d`. -/
def a (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, ∏ e ∈ n.divisors.filter (· ≤ d), e

/-- The conjecture stated in the entry: `a` is injective on `n ≥ 1`. -/
theorem main : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a m = a n → m = n := by
  sorry

end OMA.S_oeis_a220848
