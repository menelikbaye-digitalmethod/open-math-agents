import OMAStatements.S_oeis_a291624

-- Reduction oeis-a291624.R1: finite range n ≤ 300 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a291624_R1



/-- The statement for all n up to 300. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 1 < n → ¬ 4 ∣ n → ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4)

/-- The statement for all n above 300. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 1 < n → ¬ 4 ∣ n → ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291624.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a291624_R1
