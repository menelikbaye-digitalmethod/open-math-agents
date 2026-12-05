import Mathlib

/-!
# OEIS A285173: numbers n such that A002496(n+1) < A002496(n)^(1+1/n)

Source: https://oeis.org/A285173
Credit: @max-otc

Conjecture: the sequence is the complement of {1, 2, 4, 351} in the positive integers (A000027).
Conventions: A002496 has offset 1, so A002496(n) is the (n-1)-th term (0-indexed) of the increasing
list of primes of the form k^2+1. The exponent 1 + 1/n is a real number and the power is the real power.
The statement is for all n ≥ 1.
-/

namespace OMA.S_oeis_a285173

/-- A002496(n): the n-th prime of the form k^2+1, with offset 1. -/
noncomputable def A002496 (n : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ ∃ k : ℕ, p = k ^ 2 + 1) (n - 1)

/-- The defining condition of A285173: A002496(n+1) < A002496(n)^(1+1/n). -/
def Cond (n : ℕ) : Prop :=
  (A002496 (n + 1) : ℝ) < (A002496 n : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ))

theorem main : ∀ n : ℕ, 1 ≤ n → (Cond n ↔ n ∉ ({1, 2, 4, 351} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a285173
