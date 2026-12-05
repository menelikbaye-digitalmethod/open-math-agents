import OMAReductions.R_Green66_green_66_R1

-- Reduction Green66.green_66.R1.H2.R1 of step Green66.green_66.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Fourth-Power Gap Reduction of Ben Green's Open Problem 66 (`Green66`)

Eliminates `ℝ`, `X : ℝ`, `C : ℝ`, `Real.rpow (1 / 4 : ℝ)`, `Set.Icc`, and `∀ᶠ` from both the
premise and conclusion of `OMA.R_Green66_green_66_R1.H2`, reducing the real interval-constant
improvement `C * X ^ (1 / 4) → (1 / 10) * X ^ (1 / 4)` for sums of two squares to the pure
natural-number fourth-power gap improvement `(M - n) ^ 4 ≤ k ^ 4 * M → 10000 * (M + 1 - n) ^ 4 ≤ M`.
-/

namespace OMA.R_Green66_green_66_R1_H2_R1

open Filter Set

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k →
    (∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ (M - n) ^ 4 ≤ k ^ 4 * M) →
    ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ 10000 * (M + 1 - n) ^ 4 ≤ M) →
  (∀ C : ℝ, 0 < C →
    (∀ᶠ X : ℝ in atTop,
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧
        (n : ℝ) ∈ Set.Icc (X - C * X ^ (1 / 4 : ℝ)) X) →
    ∀ᶠ X : ℝ in atTop,
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧
        (n : ℝ) ∈ Set.Icc (X - (1 / 10 : ℝ) * X ^ (1 / 4 : ℝ)) X)

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ (M - n) ^ 4 ≤ k ^ 4 * M) →
    ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ 10000 * (M + 1 - n) ^ 4 ≤ M

theorem main : H1 → H2 → OMA.R_Green66_green_66_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Green66_green_66_R1_H2_R1
