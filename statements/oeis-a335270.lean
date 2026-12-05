import Mathlib

/-!
# OEIS A335270: non-prime-powers whose proper unitary divisors have integer harmonic mean

Source: https://oeis.org/A335270
Credit: Sudharsan Rajendiran

A335270 lists the numbers that are not powers of primes (at least two distinct prime factors)
for which the harmonic mean of their proper unitary divisors is an integer. Chai Wah Wu conjectured
(Dec 2020) that all terms are of the form `n * (usigma(n) - 1)` where `usigma(n) - 1` is prime,
`usigma` being the sum of unitary divisors (A034448).

Conventions: a unitary divisor of `m` is a divisor `d` with `Nat.Coprime d (m / d)`; it is proper
when `d < m`. The harmonic mean of a finite set `D` of positive integers is `card D / ∑ 1/d`,
computed in `ℚ`. Not a prime power is expressed as `1 < m.primeFactors.card` (this also excludes
`m = 1`).
-/

namespace OMA.S_oeis_a335270

/-- The unitary divisors of `m`. -/
def unitaryDivisors (m : ℕ) : Finset ℕ := m.divisors.filter fun d => Nat.Coprime d (m / d)

/-- `usigma n`: the sum of the unitary divisors of `n` (A034448). -/
def usigma (n : ℕ) : ℕ := ∑ d ∈ unitaryDivisors n, d

/-- The harmonic mean of the proper unitary divisors of `m`, in `ℚ`. -/
def harmMean (m : ℕ) : ℚ :=
  let D := (unitaryDivisors m).filter fun d => d < m
  (D.card : ℚ) / ∑ d ∈ D, (1 / (d : ℚ))

/-- Membership in A335270: `m` has at least two distinct prime factors and the harmonic mean of
its proper unitary divisors is an integer. -/
def IsTerm (m : ℕ) : Prop := 1 < m.primeFactors.card ∧ ∃ z : ℤ, harmMean m = z

/-- Conjecture (Chai Wah Wu): every term is `n * (usigma n - 1)` with `usigma n - 1` prime. -/
theorem main : ∀ m : ℕ, IsTerm m → ∃ n : ℕ, (usigma n - 1).Prime ∧ m = n * (usigma n - 1) := by
  sorry

end OMA.S_oeis_a335270
