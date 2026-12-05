import Mathlib

/-!
# Initial relations between scaled symmetric functions

In two variables, the first three complete homogeneous symmetric functions
and power sums satisfy the displayed Newton relations. They show explicitly
how the first three scaled generators n!hₙ are expressed using the scaled
power sums (n-1)!pₙ, as in the question.

Source: https://mathoverflow.net/questions/416421
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_416421

def h₁ (x y : ℤ) := x + y
def h₂ (x y : ℤ) := x^2 + x*y + y^2
def h₃ (x y : ℤ) := x^3 + x^2*y + x*y^2 + y^3
def p₁ (x y : ℤ) := x + y
def p₂ (x y : ℤ) := x^2 + y^2
def p₃ (x y : ℤ) := x^3 + y^3

theorem main : ∀ x y : ℤ, h₁ x y = p₁ x y ∧
    2 * h₂ x y = (p₁ x y)^2 + p₂ x y ∧
    6 * h₃ x y = (p₁ x y)^3 + 3 * p₁ x y * p₂ x y + 2 * p₃ x y := by sorry

end OMA.S_mo_416421