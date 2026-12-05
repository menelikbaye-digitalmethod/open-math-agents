import Mathlib

/-!
# Arithmetic elimination of x from a monic quadratic equation

Source: https://mathoverflow.net/questions/311517
Credit: @harryxo

The arithmetic part of the question asks whether the integer equation
x² + L(y,z)x + L₁(y)L₂(z) = 0 can be tested using a function of y and z alone.
The source assumes coprime auxiliary forms and a factor-swap condition on solutions.

`main` states that substituting the integer square-root expression `candidate`
decides whether an integer pair (y,z) extends to a solution. A disproof would exhibit
an equation satisfying the hypotheses and a pair for which the test fails.

Formalization notes
* The variables and all polynomial coefficients are integers. A nonhomogeneous
  linear expression has a nonzero linear part and a nonzero constant term.
* The auxiliary forms are quantified once, and their conditions apply to every
  solution. Integer division in the factor-swap condition is exact by divisibility.
* The candidate uses the integer square root of the discriminant. It is tested by
  substitution, so a negative or nonsquare discriminant cannot produce a solution.
* The equivalence concerns the arithmetic elimination question for every pair of
  the remaining variables.
-/

namespace OMA.S_mo_311517

def equation (L : ℤ → ℤ → ℤ) (P Q : ℤ → ℤ) (x y z : ℤ) : Prop :=
  x ^ 2 + L y z * x + P y * Q z = 0

def factorSwapCondition (L : ℤ → ℤ → ℤ) (P Q : ℤ → ℤ) : Prop :=
  ∃ (a₀ a₁ b₀ b₁ : ℤ), a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ b₀ ≠ 0 ∧ b₁ ≠ 0 ∧
    ∀ x y z : ℤ, equation L P Q x y z →
      Int.gcd (a₁ * y + a₀) (b₁ * z + b₀) = 1 ∧
      ∃ u v : ℤ, 1 < u ∧ 1 < v ∧ u ∣ a₁ * y + a₀ ∧ v ∣ b₁ * z + b₀ ∧
        u * v = x ∧ equation L P Q ((a₁ * y + a₀) / u * ((b₁ * z + b₀) / v)) y z

def candidate (L : ℤ → ℤ → ℤ) (P Q : ℤ → ℤ) (y z : ℤ) : ℤ :=
  (Int.sqrt ((L y z) ^ 2 - 4 * P y * Q z) - L y z) / 2

theorem main : ∀ (a b c d e f g : ℤ),
    (a ≠ 0 ∨ b ≠ 0) → c ≠ 0 → d ≠ 0 → e ≠ 0 → f ≠ 0 → g ≠ 0 →
    let L := fun y z : ℤ ↦ a * y + b * z + c
    let P := fun y : ℤ ↦ d * y + e
    let Q := fun z : ℤ ↦ f * z + g
    factorSwapCondition L P Q →
    ∀ y z : ℤ,
      (∃ x : ℤ, equation L P Q x y z) ↔ equation L P Q (candidate L P Q y z) y z := by
  sorry

end OMA.S_mo_311517
