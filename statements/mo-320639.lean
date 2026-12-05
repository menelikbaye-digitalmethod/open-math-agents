import Mathlib

/-!
# Cartesian products on the unit circle
The question asks how large a Cartesian product contained in a real plane
curve can be. For the unit circle, no three distinct x-coordinates can
share a y-coordinate; the four points (±3/5, ±4/5) give a 2 by 2 product.

Source: https://mathoverflow.net/questions/320639
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_320639

theorem main : (∀ x₁ x₂ x₃ y : ℝ,
    x₁^2+y^2=1 → x₂^2+y^2=1 → x₃^2+y^2=1 →
      x₁=x₂ ∨ x₁=x₃ ∨ x₂=x₃) ∧
    (∀ x ∈ ({(3:ℝ)/5, -3/5} : Finset ℝ),
      ∀ y ∈ ({(4:ℝ)/5, -4/5} : Finset ℝ), x^2+y^2=1) := by sorry

end OMA.S_mo_320639