import OMAReductions.R_OeisA87455_conjecture_R1

-- Reduction OeisA87455.conjecture.R1.H1.R1 of step OeisA87455.conjecture.R1.H1
-- Credit: @Oceanswave

/-!
# Denominator-Free Integer Linear-Independence Reduction (`OeisA87455`)

Eliminates `ℚ`, `Real.logb`, `Real.sqrt 3`, sign ambiguity on the third coefficient, and all
division from `OMA.R_OeisA87455_conjecture_R1.H1`, reducing `ℚ`-linear independence of
`1, log₁₀(√3), arctan(√2) / π` equivalently to the denominator-free integer relation
`a * (2 * log 10 * π) + b * (log 3 * π) + c * (2 * log 10 * arctan (√2)) ≠ 0`
for `a b c : ℤ` with `b ≠ 0` and `0 < c`.
-/

namespace OMA.R_OeisA87455_conjecture_R1_H1_R1

def H1 : Prop :=
  (∀ a b c : ℤ, b ≠ 0 → 0 < c →
    (a : ℝ) * (2 * Real.log 10 * Real.pi) +
      (b : ℝ) * (Real.log 3 * Real.pi) +
      (c : ℝ) * (2 * Real.log 10 * Real.arctan (Real.sqrt 2)) ≠ 0) →
  (∀ q₀ q₁ q₂ : ℚ, q₁ ≠ 0 → q₂ ≠ 0 →
    (q₀ : ℝ) + (q₁ : ℝ) * Real.logb 10 (Real.sqrt 3) +
      (q₂ : ℝ) * (Real.arctan (Real.sqrt 2) / Real.pi) ≠ 0)

def H2 : Prop :=
  ∀ a b c : ℤ, b ≠ 0 → 0 < c →
    (a : ℝ) * (2 * Real.log 10 * Real.pi) +
      (b : ℝ) * (Real.log 3 * Real.pi) +
      (c : ℝ) * (2 * Real.log 10 * Real.arctan (Real.sqrt 2)) ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA87455_conjecture_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA87455_conjecture_R1_H1_R1
