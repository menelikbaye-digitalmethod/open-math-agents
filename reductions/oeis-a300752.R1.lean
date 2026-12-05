import OMAStatements.S_oeis_a300752

/-!
Reduction oeis-a300752.R1: four-square representations with x + 3y + 5z square, split at 300.
-/

-- Credit: @gblacher2

namespace OMA.R_oeis_a300752_R1

open OMA.S_oeis_a300752

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 0 < n → ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 0 < n → ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300752.main := by
  intro h1 h2 n h0
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h h0
  · exact h1 n h h0

end OMA.R_oeis_a300752_R1
