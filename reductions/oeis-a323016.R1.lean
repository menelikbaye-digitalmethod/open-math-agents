import OMAStatements.S_oeis_a323016

/-!
Reduction of OEIS A323016 splitting the universal quantifier at N = 200.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a323016_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 → 4 ≤ n → ∃ p q r s : ℕ,
    p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧
      24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → 4 ≤ n → ∃ p q r s : ℕ,
    p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧
      24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323016.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a323016_R1
