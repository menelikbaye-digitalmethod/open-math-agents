import OMAStatements.S_oeis_a361930

/-!
Reduction of OEIS A361930 splitting the universal quantifier at N = 100.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a361930_R1

def H1 : Prop :=
  ∀ P : ℕ, P ≤ 100 → P.Prime → 5 ≤ P → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4

def H2 : Prop :=
  ∀ P : ℕ, 100 < P → P.Prime → 5 ≤ P → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361930.main := by
  intro h1 h2 P
  rcases Nat.lt_or_ge 100 P with h | h
  · exact h2 P h
  · exact h1 P h

end OMA.R_oeis_a361930_R1
