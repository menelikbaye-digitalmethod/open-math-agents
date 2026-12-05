import Mathlib

/-!
# OEIS A344422: palindromes having more divisors than all smaller palindromes

Source: https://oeis.org/A344422
Credit: Sudharsan Rajendiran

A344422 (offset 1) lists the (decimal) palindromes having more divisors than all smaller
palindromes: 1, 2, 4, 6, 44, 66, 252, 2112, ... Two conjectures are stated in the OEIS entry:
Jon E. Schoenfield (Jun 22 2021): all terms after `a(1) = 1` are even;
Bhupendra Kumar Singh (Feb 05 2026): all terms after `a(5) = 44` are divisible by 3.
We state both as a conjunction.

Conventions: a palindrome is a positive integer whose base-10 digit list equals its reverse
(`0` is excluded); the number of divisors is `(Nat.divisors m).card`. The sequence is
`a n = Nat.nth IsTerm (n - 1)` for `n ≥ 1` (`Nat.nth` is 0-indexed).
-/

namespace OMA.S_oeis_a344422

/-- `m` is a positive decimal palindrome. -/
def IsPal (m : ℕ) : Prop := 0 < m ∧ (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- `m` is a palindrome with more divisors than every smaller palindrome. -/
def IsTerm (m : ℕ) : Prop :=
  IsPal m ∧ ∀ k < m, IsPal k → (Nat.divisors k).card < (Nat.divisors m).card

/-- A344422(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

theorem main : (∀ n : ℕ, 2 ≤ n → Even (a n)) ∧ (∀ n : ℕ, 6 ≤ n → 3 ∣ a n) := by
  sorry

end OMA.S_oeis_a344422
