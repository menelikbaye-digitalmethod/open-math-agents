import Mathlib

/-!
# OEIS A104169: highly decomposable Smith numbers

Source: https://oeis.org/A104169
Credit: Sudharsan Rajendiran

A104169 lists the highly decomposable Smith numbers: Smith numbers that set a record for the number
of prime factors (counted with multiplicity), starting from the first Smith number `4`. The entry
(Shyam Sunder Gupta, 2005) records the conjecture that, except for `27`, all highly decomposable
Smith numbers are even.

Conventions: a Smith number is a composite `m` (`1 < m`, not prime) whose decimal digit sum equals
the sum of the decimal digit sums of its prime factors counted with multiplicity
(`Nat.primeFactorsList`). `m` sets a record when every smaller Smith number has strictly fewer
prime factors counted with multiplicity. This reproduces the listed terms
`4, 27, 378, 576, 2688, ...`.
-/

namespace OMA.S_oeis_a104169

/-- Decimal digit sum. -/
def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- `m` is a Smith number (A006753). -/
def IsSmith (m : ℕ) : Prop :=
  1 < m ∧ ¬ m.Prime ∧ digitSum m = (m.primeFactorsList.map digitSum).sum

/-- `m` is a highly decomposable Smith number: a Smith number with more prime factors (counted with
multiplicity) than every smaller Smith number. -/
def IsHDSmith (m : ℕ) : Prop :=
  IsSmith m ∧ ∀ s < m, IsSmith s → s.primeFactorsList.length < m.primeFactorsList.length

theorem main : ∀ m : ℕ, IsHDSmith m → m ≠ 27 → Even m := by
  sorry

end OMA.S_oeis_a104169
