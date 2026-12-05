import Mathlib

/-!
# OEIS A342358: balanced, arithmetic and harmonic numbers

Source: https://oeis.org/A342358
Credit: Sudharsan Rajendiran

A342358 lists the numbers `m` that are balanced (A020492: `phi(m) ∣ sigma(m)`), arithmetic
(A003601: `tau(m) ∣ sigma(m)`) and harmonic (A001599: `sigma(m) ∣ m * tau(m)`), i.e. such that
`sigma(m)/phi(m)`, `sigma(m)/tau(m)` and `m*tau(m)/sigma(m)` are all integers. The OEIS entry
conjectures that 1 is the only odd term (motivated by Ore's conjecture that 1 is the only odd
harmonic number). We state: every odd `m ≥ 1` in the sequence equals 1.

Conventions: `phi = Nat.totient`, `tau m = m.divisors.card`, `sigma m = Sum_{d ∣ m} d`.
-/

namespace OMA.S_oeis_a342358

/-- `sigma m`, the sum of divisors. -/
def sigma (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

/-- `tau m`, the number of divisors. -/
def tau (m : ℕ) : ℕ := m.divisors.card

/-- `m` is a term of A342358. -/
def IsTerm (m : ℕ) : Prop :=
  1 ≤ m ∧ Nat.totient m ∣ sigma m ∧ tau m ∣ sigma m ∧ sigma m ∣ m * tau m

theorem main : ∀ m : ℕ, IsTerm m → Odd m → m = 1 := by
  sorry

end OMA.S_oeis_a342358
