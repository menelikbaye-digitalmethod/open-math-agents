import OMAStatements.S_oeis_a257317

/-!
Reduction of OEIS A257317 splitting the universal quantifier at N = 300.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a257317_R1

open OMA.S_oeis_a257317

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 0 < n → ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 0 < n → ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257317.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a257317_R1
