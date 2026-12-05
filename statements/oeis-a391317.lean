import Mathlib

/-!
# OEIS A391317: Smallest number with a subset of proper divisors summing to the n-th weird number

Source: https://oeis.org/A391317
Credit: Sudharsan Rajendiran

A391317(n) (offset 1; data 48, 420, 1680, 2520, 3120, ...) is the smallest positive integer that has
at least one subset of proper divisors that adds to the n-th weird number (A006037(n)). The entry
states that this sequence is conjectured to be a subsequence of A005101 (the abundant numbers),
i.e. every term is abundant.

Conventions: a weird number (A006037) is an abundant number (sum of proper divisors greater than
the number) that is not semiperfect (not a sum of a subset of its proper divisors); the n-th weird
number is `Nat.nth Weird (n - 1)` for `n ≥ 1` (there are infinitely many weird numbers). `a n` is the
`sInf` of the admissible positive integers (nonempty, as a multiple of the weird number `w`, e.g.
`2 w`, has `w` among its proper divisors). Being a subsequence of A005101 is stated as: every term
`a n`, `n ≥ 1`, is abundant.
-/

namespace OMA.S_oeis_a391317

/-- `m` is abundant (A005101): the sum of its proper divisors exceeds `m`. -/
def Abundant (m : ℕ) : Prop := m < ∑ d ∈ m.properDivisors, d

/-- `m` is weird (A006037): abundant and not a sum of distinct proper divisors of `m`. -/
def Weird (m : ℕ) : Prop := Abundant m ∧ ¬ ∃ s ⊆ m.properDivisors, ∑ d ∈ s, d = m

/-- The n-th weird number (offset 1). -/
noncomputable def weird (n : ℕ) : ℕ := Nat.nth Weird (n - 1)

/-- A391317(n): the smallest positive `m` with a subset of proper divisors summing to `weird n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∃ s ⊆ m.properDivisors, ∑ d ∈ s, d = weird n}

theorem main : ∀ n : ℕ, 1 ≤ n → Abundant (a n) := by
  sorry

end OMA.S_oeis_a391317
