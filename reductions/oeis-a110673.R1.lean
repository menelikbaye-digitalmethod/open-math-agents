import OMAStatements.S_oeis_a110673

/-!
Reduction of OEIS A110673 splitting the universal quantifier at N = 500.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a110673_R1

open OMA.S_oeis_a110673

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 500 → IsTerm n → Odd n

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → IsTerm n → Odd n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110673.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a110673_R1
