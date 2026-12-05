import Mathlib

/-!
# OEIS A282058: not triangular and not a triangular number plus two odd squares

Source: https://oeis.org/A282058
Credit: Sudharsan Rajendiran

A282058 lists the positive integers that are not triangular numbers and cannot be written as the
sum of a triangular number and two odd squares. The sequence is conjectured to be complete
(cf. Z.-W. Sun, 2009, Conjecture 1.2 (ii)), i.e. its 25 known terms
`4, 7, 9, 14, 22, 42, 43, 48, 52, 67, 69, 72, 87, 114, 144, 157, 159, 169, 357, 402, 489, 507, 939,
952, 1029` are all of them. We state: a positive integer `n` has this property if and only if it
is one of these 25 numbers.

Conventions: triangular numbers are `k(k+1)/2` for `k ≥ 0` (so `0` is triangular and may be used
as the triangular summand); odd squares are `(2i+1)^2` and `(2j+1)^2` for `i, j ≥ 0`.
-/

namespace OMA.S_oeis_a282058

/-- `n` is a triangular number `k(k+1)/2`. -/
def IsTri (n : ℕ) : Prop := ∃ k : ℕ, n = k * (k + 1) / 2

/-- `n` is the sum of a triangular number and two odd squares. -/
def IsTriPlusTwoOddSq (n : ℕ) : Prop :=
  ∃ k i j : ℕ, n = k * (k + 1) / 2 + (2 * i + 1) ^ 2 + (2 * j + 1) ^ 2

/-- The known terms of A282058. -/
def known : Finset ℕ :=
  {4, 7, 9, 14, 22, 42, 43, 48, 52, 67, 69, 72, 87, 114, 144, 157, 159, 169, 357, 402, 489, 507,
    939, 952, 1029}

theorem main : ∀ n : ℕ, 0 < n → (¬ IsTri n ∧ ¬ IsTriPlusTwoOddSq n ↔ n ∈ known) := by
  sorry

end OMA.S_oeis_a282058
