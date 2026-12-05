import OMAStatements.S_oeis_a087811

/-!
Reduction of OEIS A087811 splitting the universal quantifier at N = 200.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a087811_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 → 1 < n →
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → 1 < n →
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087811.main := by
  intro h1 h2 n hgt
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h hgt
  · exact h1 n h hgt

end OMA.R_oeis_a087811_R1
