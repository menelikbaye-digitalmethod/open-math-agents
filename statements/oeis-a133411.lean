import Mathlib

/-!
# OEIS A133411: smallest highly composite number of the form k*a(n-1), k > 1

Source: https://oeis.org/A133411
Credit: @max-otc

Conjecture: A133411 is a subsequence of A019505, i.e. every term of A133411 occurs in A019505.
Conventions: both sequences have offset 1 (index 0 holds a junk value 1 and is never used).
A019505: a(1)=1, a(n) is the smallest number with the same number of divisors as 2*a(n-1).
A133411: a(1)=1, a(n) is the least highly composite number that is a proper multiple of a(n-1).
Highly composite: m > 0 and d(j) < d(m) for all 0 < j < m.
'Subsequence' is read as: every term of A133411 equals some term of A019505.
-/

namespace OMA.S_oeis_a133411

/-- Highly composite number: positive, with strictly more divisors than every smaller positive integer. -/
def IsHC (m : ℕ) : Prop :=
  0 < m ∧ ∀ j, 0 < j → j < m → (Nat.divisors j).card < (Nat.divisors m).card

/-- A133411 with offset 1 (index 0 is junk). -/
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (n + 2) => sInf {m : ℕ | IsHC m ∧ a (n + 1) ∣ m ∧ a (n + 1) < m}

/-- A019505 with offset 1 (index 0 is junk). -/
noncomputable def b : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (n + 2) => sInf {m : ℕ | 0 < m ∧ (Nat.divisors m).card = (Nat.divisors (2 * b (n + 1))).card}

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ b m = a n := by
  sorry

end OMA.S_oeis_a133411
