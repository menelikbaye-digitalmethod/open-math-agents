import OMAStatements.S_oeis_a306400

/-!
Reduction oeis-a306400.R1: primes p = 5 mod 6 sit inside a twin pair around p + q^2, split at 1000.
-/

-- Credit: @gblacher2

namespace OMA.R_oeis_a306400_R1

open OMA.S_oeis_a306400

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 1000 → Nat.Prime p → p % 6 = 5 → ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1)

def H2 : Prop :=
  ∀ p : ℕ, 1000 < p → Nat.Prime p → p % 6 = 5 → ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306400.main := by
  intro h1 h2 p hp h5
  rcases Nat.lt_or_ge 1000 p with h | h
  · exact h2 p h hp h5
  · exact h1 p h hp h5

end OMA.R_oeis_a306400_R1
