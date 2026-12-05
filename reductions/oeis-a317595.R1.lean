import OMAStatements.S_oeis_a317595

/-!
Reduction oeis-a317595.R1: splits the Goldbach definedness conjecture at n = 300.
-/

-- Credit: @gblacher2

namespace OMA.R_oeis_a317595_R1

open OMA.S_oeis_a317595

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 2 ≤ n → DefinedAt n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 2 ≤ n → DefinedAt n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a317595.main := by
  intro h1 h2 n h2n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h h2n
  · exact h1 n h h2n

end OMA.R_oeis_a317595_R1
