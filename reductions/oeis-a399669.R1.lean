import OMAStatements.S_oeis_a399669

/-!
# oeis-a399669: split off the finite range

H1 is the statement for `n ≤ 345`, a finite computation checked case by case.
H2 is the open part `n > 345`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a399669_R1

open OMA.S_oeis_a399669

/-- The finite range `n ≤ 345`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 345 →
    (105 < n → ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧
    ¬ (2 * n - p).Prime ∧ (2 * n + 2 - p).Prime)

/-- The open part `n > 345`. -/
def H2 : Prop :=
  ∀ n : ℕ, 345 < n →
    (105 < n → ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧
    ¬ (2 * n - p).Prime ∧ (2 * n + 2 - p).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399669.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 345 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a399669_R1
