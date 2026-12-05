import OMAStatements.S_oeis_a300751

/-!
Reduction of OEIS A300751 splitting the universal quantifier at N = 250.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a300751_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 250 → 0 < n → ∃ x y z w : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)

def H2 : Prop :=
  ∀ n : ℕ, 250 < n → 0 < n → ∃ x y z w : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300751.main := by
  intro h1 h2 n hpos
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h hpos
  · exact h1 n h hpos

end OMA.R_oeis_a300751_R1
