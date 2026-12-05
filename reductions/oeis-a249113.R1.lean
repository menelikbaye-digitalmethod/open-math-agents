import OMAStatements.S_oeis_a249113

/-!
# oeis-a249113: split off the finite range

H1 is the statement for `n ≤ 300`, a finite computation checked case by case.
H2 is the open part `n > 300`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a249113_R1

open OMA.S_oeis_a249113

/-- The finite range `n ≤ 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 →
    (1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
    (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧
    (n + k₃ * (k₃ + 1) / 2).Prime)

/-- The open part `n > 300`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    (1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
    (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧
    (n + k₃ * (k₃ + 1) / 2).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249113.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a249113_R1
