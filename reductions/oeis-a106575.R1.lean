import OMAStatements.S_oeis_a106575

/-!
Reduction of OEIS A106575 splitting the universal quantifier at N = 150.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a106575_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 150 → 0 < m →
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p)

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → 0 < m →
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a106575.main := by
  intro h1 h2 m
  rcases Nat.lt_or_ge 150 m with h | h
  · exact h2 m h
  · exact h1 m h

end OMA.R_oeis_a106575_R1
