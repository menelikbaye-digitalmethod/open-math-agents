import OMAStatements.S_oeis_a248588

/-!
Finite-range reduction of oeis-a248588 at N = 100.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a248588_R1

open ArithmeticFunction

def H1 : Prop := ∀ n : ℕ, n ≤ 100 → 0 < n → ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 m

def H2 : Prop := ∀ n : ℕ, 100 < n → 0 < n → ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248588.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 100 n with h | h
  · exact h2 n h hn
  · exact h1 n h hn

end OMA.R_oeis_a248588_R1
