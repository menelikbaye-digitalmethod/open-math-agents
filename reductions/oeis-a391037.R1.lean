import OMAStatements.S_oeis_a391037

-- Reduction oeis-a391037.R1: finite range n ≤ 512 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a391037_R1

open OMA.S_oeis_a391037

/-- Finite range (n ≤ 512). -/
def H1 : Prop :=
  ∀ c : ℕ, c ∈ ({1, 5, 7} : Set ℕ) → ∀ n : ℕ, 0 < n → n ≤ 512 → ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧ n = c * ((p - 1) / 2) ^ 4 + (q - 1) ^ 2 / 2 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4

/-- Open tail (beyond 512). -/
def H2 : Prop :=
  ∀ c : ℕ, c ∈ ({1, 5, 7} : Set ℕ) → ∀ n : ℕ, 512 < n → ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧ n = c * ((p - 1) / 2) ^ 4 + (q - 1) ^ 2 / 2 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391037.main := by
  intro h1 h2 c hc n hn
  rcases Nat.lt_or_ge 512 n with h | h
  · exact h2 c hc n h
  · exact h1 c hc n hn h

end OMA.R_oeis_a391037_R1
