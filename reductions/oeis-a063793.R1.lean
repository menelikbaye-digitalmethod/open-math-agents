import OMAStatements.S_oeis_a063793

/-!
Finite-range reduction of oeis-a063793 at N = 100.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a063793_R1

def H1 : Prop := ∀ p : ℕ, p ≤ 100 → p.Prime → p ≠ 2 →
    ∃ q : ℕ, q.Prime ∧ (q + p + 1).Prime ∧ ∀ r : ℕ, q < r → r < q + p + 1 → ¬ r.Prime

def H2 : Prop := ∀ p : ℕ, 100 < p → p.Prime → p ≠ 2 →
    ∃ q : ℕ, q.Prime ∧ (q + p + 1).Prime ∧ ∀ r : ℕ, q < r → r < q + p + 1 → ¬ r.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a063793.main := by
  intro h1 h2 p hp hne
  rcases Nat.lt_or_ge 100 p with h | h
  · exact h2 p h hp hne
  · exact h1 p h hp hne

end OMA.R_oeis_a063793_R1
