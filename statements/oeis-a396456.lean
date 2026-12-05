import Mathlib

/-!
# OEIS A396456: smallest prime greater than the n-th prime-complete number

Source: https://oeis.org/A396456
Credit: Sudharsan Rajendiran

An integer is prime-complete if it has at least one prime divisor and its prime divisors are
exactly `2, 3, ..., prime(k)` for some `k ≥ 1`. A396456(n) is the smallest prime greater than the
`n`-th prime-complete number. A double (two prime-complete numbers in one prime gap, i.e. two
prime-complete numbers with the same next prime) occurs for the shared next-primes `37, 97, 487`
and `4621`, and no further double exists below `10^12`. The entry conjectures (from a density
heuristic) that this list of doubles is complete and that no triple occurs. We state both: the set
of primes that are the next prime of two different prime-complete numbers is exactly
`{37, 97, 487, 4621}`, and no prime is the next prime of three different prime-complete numbers.
(The growth rate of the counting function in the entry is part of the heuristic and is not stated.)

Conventions: `nextPrime x` is the least prime `p > x`. Prime-complete is
`2 ≤ x ∧ ∀ p q, p.Prime → q.Prime → q ∣ x → p ≤ q → p ∣ x`.
-/

namespace OMA.S_oeis_a396456

/-- `x` is prime-complete: it has a prime divisor and every prime up to its largest prime divisor
divides it. -/
def PrimeComplete (x : ℕ) : Prop :=
  2 ≤ x ∧ ∀ p q : ℕ, p.Prime → q.Prime → q ∣ x → p ≤ q → p ∣ x

/-- The smallest prime greater than `x`. -/
noncomputable def nextPrime (x : ℕ) : ℕ :=
  sInf {p | p.Prime ∧ x < p}

theorem main :
    {q : ℕ | ∃ x y : ℕ, x ≠ y ∧ PrimeComplete x ∧ PrimeComplete y ∧
        nextPrime x = q ∧ nextPrime y = q} = {37, 97, 487, 4621} ∧
      ∀ x y z : ℕ, PrimeComplete x → PrimeComplete y → PrimeComplete z → x < y → y < z →
        ¬ (nextPrime x = nextPrime y ∧ nextPrime y = nextPrime z) := by
  sorry

end OMA.S_oeis_a396456
