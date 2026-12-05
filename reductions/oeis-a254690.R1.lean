import OMAStatements.S_oeis_a254690

/-!
# oeis-a254690: split off the finite range

H1 is the statement for `n ≤ 300`, a finite computation checked case by case.
H2 is the open part `n > 300`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a254690_R1

open OMA.S_oeis_a254690

/-- The finite range `n ≤ 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 →
    (7 ≤ n →
    ∃ p₁ p₂ r : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧
    r.Prime ∧ (r + 6).Prime ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6)

/-- The open part `n > 300`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    (7 ≤ n →
    ∃ p₁ p₂ r : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧
    r.Prime ∧ (r + 6).Prime ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254690.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a254690_R1
