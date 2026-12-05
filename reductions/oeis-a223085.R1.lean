import OMAStatements.S_oeis_a223085

/-!
# Reduction oeis-a223085.R1 of A223085: Trajectory of 82 under A006369.
Splits the conjecture at n = 200 into a finite range H1 and the open tail H2.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a223085_R1

open OMA.S_oeis_a223085

def H1 : Prop := ∀ n : ℕ, n ≤ 200 → 2 ≤ n → a n ≠ a 1

def H2 : Prop := ∀ n : ℕ, 200 < n → 2 ≤ n → a n ≠ a 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a223085.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h hn
  · exact h1 n h hn

end OMA.R_oeis_a223085_R1
