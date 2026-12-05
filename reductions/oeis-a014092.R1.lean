import OMAStatements.S_oeis_a014092

-- Reduction oeis-a014092.R1: finite range up to 400 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a014092_R1

open OMA.S_oeis_a014092

/-- Finite range (n ≤ 400). -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 400 → n > 2 → IsNotSumOfTwoPrimes n → Odd n

/-- Open tail (beyond 400). -/
def H2 : Prop :=
  ∀ n : ℕ, 400 < n → n > 2 → IsNotSumOfTwoPrimes n → Odd n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a014092.main := by
  intro h1 h2 n q0 q1
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h q0 q1
  · exact h1 n h q0 q1

end OMA.R_oeis_a014092_R1
