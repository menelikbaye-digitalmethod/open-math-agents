import OMAStatements.S_oeis_a113604

/-! Reduction of A113604 (if no iterate of k + digitSum k from n is prime then 3 divides n) to the finite range n at most 200 and the open tail n greater than 200. -/
-- Credit: @gblacher2

open OMA.S_oeis_a113604

namespace OMA.R_oeis_a113604_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 200 → 1 ≤ n → vanishes n → 3 ∣ n

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → 1 ≤ n → vanishes n → 3 ∣ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113604.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a113604_R1
