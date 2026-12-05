import Mathlib

/-!
# OEIS A325023: multiperfect m with m*(m-tau(m))/sigma(m) an integer

Source: https://oeis.org/A325023
Credit: Sudharsan Rajendiran

A325023 lists the multiperfect numbers `m` (those with `m ∣ sigma(m)`, A007691) such that
`m*(m - tau(m))/sigma(m)` is an integer. Jaroslav Krizek (Mar 2019) conjectures that these are
exactly the numbers `m` for which all three of `sigma(m)/m`, `m*tau(m)/sigma(m)` and
`m*(m - tau(m))/sigma(m)` are integers. (The entry's lists of the corresponding values of `g` and `h`
have the two labels interchanged; this does not affect the claim.)

We state the conjecture as an equality of sets of positive integers. The inclusion from right to
left is immediate; the content is that every term `m` also has `sigma(m) ∣ m*tau(m)`.

Conventions: `sigma m = ∑ d ∈ m.divisors, d`, `tau m = m.divisors.card`; integrality of a quotient
`x/y` of naturals is `y ∣ x`. Since `tau m ≤ m`, the natural subtraction `m - tau m` is exact.
-/

namespace OMA.S_oeis_a325023

/-- The sum of divisors `sigma(m)`. -/
def sigma (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

/-- The number of divisors `tau(m)`. -/
def tau (m : ℕ) : ℕ := m.divisors.card

/-- Membership in A325023: `m` is multiperfect and `sigma(m)` divides `m*(m - tau(m))`. -/
def IsTerm (m : ℕ) : Prop := 0 < m ∧ m ∣ sigma m ∧ sigma m ∣ m * (m - tau m)

/-- Krizek's conjecture: the terms are exactly the positive `m` for which `sigma(m)/m`,
`m*tau(m)/sigma(m)` and `m*(m - tau(m))/sigma(m)` are all integers. -/
theorem main :
    {m : ℕ | IsTerm m} =
      {m : ℕ | 0 < m ∧ m ∣ sigma m ∧ sigma m ∣ m * tau m ∧ sigma m ∣ m * (m - tau m)} := by
  sorry

end OMA.S_oeis_a325023
