import OMAStatements.S_oeis_a230140

/-!
Reduction of OEIS A230140 splitting the universal quantifier at N = 200.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a230140_R1

open OMA.S_oeis_a230140

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 → 2 < n → ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
    InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1)

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → 2 < n → ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
    InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230140.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a230140_R1
