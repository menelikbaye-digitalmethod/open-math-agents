import OMAStatements.S_oeis_a258141

/-!
Reduction oeis-a258141.R1: splits the p^2 + q prime-window conjecture at n = 250.
-/

-- Credit: @gblacher2

namespace OMA.R_oeis_a258141_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 250 → 0 < n → ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧
    n + r = p ^ 2 + q

def H2 : Prop :=
  ∀ n : ℕ, 250 < n → 0 < n → ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧
    n + r = p ^ 2 + q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258141.main := by
  intro h1 h2 n h0
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h h0
  · exact h1 n h h0

end OMA.R_oeis_a258141_R1
