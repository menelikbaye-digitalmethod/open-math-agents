import Mathlib

/-!
# OEIS A363295: all unitary weird numbers are congruent to 10 modulo 20

Source: https://oeis.org/A363295
Credit: Sudharsan Rajendiran

A363295 lists the numbers `k` such that `k` and `k+20` are consecutive unitary weird numbers
(A064114). Amiram Eldar conjectures (May 2023) that all the unitary weird numbers are of the form
`20k + 10`, and thus 20 is the least gap between consecutive unitary weird numbers (verified for
the 16326260 unitary weird numbers below `10^10`). We state the main claim: every unitary weird
number `n` satisfies `n % 20 = 10` (the claim about the least gap is a consequence).

Conventions (A064114): a unitary divisor of `n` is a divisor `d` with `gcd(d, n/d) = 1`;
`n` is unitary abundant (A034683) if the sum of its unitary divisors exceeds `2n`; `n` is unitary
pseudoperfect (A293188) if `n` is the sum of a subset of its aliquot (i.e. `< n`) unitary
divisors; `n` is unitary weird if it is unitary abundant but not unitary pseudoperfect.
-/

namespace OMA.S_oeis_a363295

/-- The unitary divisors of `n`: divisors `d` with `gcd(d, n/d) = 1`. -/
def unitaryDivisors (n : ℕ) : Finset ℕ := n.divisors.filter fun d => Nat.Coprime d (n / d)

/-- `n` is a unitary weird number (A064114): unitary abundant but not unitary pseudoperfect. -/
def IsUnitaryWeird (n : ℕ) : Prop :=
  2 * n < ∑ d ∈ unitaryDivisors n, d ∧
    ¬ ∃ s ⊆ (unitaryDivisors n).filter (· < n), ∑ d ∈ s, d = n

theorem main : ∀ n : ℕ, IsUnitaryWeird n → n % 20 = 10 := by
  sorry

end OMA.S_oeis_a363295
