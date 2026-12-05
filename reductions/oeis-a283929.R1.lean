import OMAStatements.S_oeis_a283929

/-!
# oeis-a283929: split off the finite range

H1 is the statement for `n ≤ 300`, a finite computation checked case by case.
H2 is the open part `n > 300`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a283929_R1

open OMA.S_oeis_a283929

/-- The finite range `n ≤ 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 →
    (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧
    p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n)

/-- The open part `n > 300`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧
    p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a283929.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a283929_R1
