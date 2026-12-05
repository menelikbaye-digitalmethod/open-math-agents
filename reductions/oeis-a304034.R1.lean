import OMAStatements.S_oeis_a304034

/-!
# oeis-a304034: split off the finite range

H1 is the statement for `n ≤ 300`, a finite computation checked case by case.
H2 is the open part `n > 300`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a304034_R1

open OMA.S_oeis_a304034

/-- The finite range `n ≤ 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 →
    (11 < n →
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
    Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧
    n = p + 2 ^ k + (1 + n % 2) * 3 ^ m)

/-- The open part `n > 300`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    (11 < n →
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
    Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧
    n = p + 2 ^ k + (1 + n % 2) * 3 ^ m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304034.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a304034_R1
