import OMAStatements.S_oeis_a343897

/-!
Reduction of OEIS A343897 splitting the universal quantifier at N = 250.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a343897_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 250 → 3 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧
    IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 250 < n → 3 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧
    IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343897.main := by
  intro h1 h2 n hgt
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h hgt
  · exact h1 n h hgt

end OMA.R_oeis_a343897_R1
