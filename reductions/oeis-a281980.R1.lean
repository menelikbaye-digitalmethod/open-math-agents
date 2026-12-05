import OMAStatements.S_oeis_a281980

/-!
Reduction of OEIS A281980 splitting the universal quantifier at N = 250.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a281980_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 250 → ∃ a b t : ℕ, OMA.S_oeis_a281980.IsTerm t ∧ n = a ^ 2 + b ^ 2 + t

def H2 : Prop :=
  ∀ n : ℕ, 250 < n → ∃ a b t : ℕ, OMA.S_oeis_a281980.IsTerm t ∧ n = a ^ 2 + b ^ 2 + t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281980.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a281980_R1
