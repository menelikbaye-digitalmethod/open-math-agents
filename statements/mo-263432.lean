import Mathlib

/-!
# The unit square example

The question states that a unit square contains a disk of diameter 1 and has
diameter √2. We verify its coordinate form: the disk centered at (1/2,1/2)
of radius 1/2 lies in the square, every squared distance in the square is at
most 2, and opposite vertices attain 2. This does not prove optimality among
all affine images of a parallelogram.

Source: https://mathoverflow.net/questions/263432
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_263432

theorem main :
    (∀ x y : ℝ, (x - 1/2)^2 + (y - 1/2)^2 ≤ 1/4 →
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1) ∧
    (∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ x₁ → x₁ ≤ 1 → 0 ≤ y₁ → y₁ ≤ 1 →
      0 ≤ x₂ → x₂ ≤ 1 → 0 ≤ y₂ → y₂ ≤ 1 →
      (x₁ - x₂)^2 + (y₁ - y₂)^2 ≤ 2) ∧
    ((1 : ℝ) - 0)^2 + (1 - 0)^2 = 2 := by sorry

end OMA.S_mo_263432