import Mathlib
/-! # Implicit function theorem for subdifferentiable convex functions
Source: https://mathoverflow.net/questions/355738

An unconditional convex-subdifferential analogue would at least supply a local lower
supporting slope (or an ordinary derivative) at the base point. This tests that
conclusion in dimension one, even for a jointly convex equation with unique zeros
and a nonzero partial derivative in the unknown. -/
namespace OMA.S_mo_355738
open Filter
theorem main : ∀ F : ℝ × ℝ → ℝ, ConvexOn ℝ Set.univ F →
    (∀ p, ∃ a b : ℝ, ∀ q : ℝ × ℝ, F p + a*(q.1-p.1) + b*(q.2-p.2) ≤ F q) →
    F (0,0) = 0 → HasDerivAt (fun x => F (x,0)) 1 0 →
    (∀ y : ℝ, ∃! x : ℝ, F (x,y) = 0) →
    ∃ g : ℝ → ℝ, (∀ᶠ y in nhds 0, F (g y,y) = 0) ∧
      (DifferentiableAt ℝ g 0 ∨ ∃ s : ℝ, ∀ᶠ y in nhds 0, g 0 + s*y ≤ g y) := by sorry
end OMA.S_mo_355738
