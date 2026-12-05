import Mathlib

/-! # Introducing new poles
https://mathoverflow.net/questions/141739 -/
namespace OMA.S_mo_141739
open Complex MeasureTheory
/-- A family of entire segment integrals computed by a substitution introducing
a pole of order `m+1` at zero. The pole is certified by its nonvanishing
entire numerator after multiplication by `z^(m+1)`. -/
theorem main : ∀ m : ℕ,
    Differentiable ℂ (fun w : ℂ => (2 * Complex.cos w)^m) ∧
    (let F : ℂ → ℂ := fun z => (1 + z^2)^m / z^(m+1)
     (∃ G : ℂ → ℂ, Differentiable ℂ G ∧ G 0 ≠ 0 ∧
       ∀ z : ℂ, z ≠ 0 → z^(m+1) * F z = G z) ∧
     (∫ t : ℝ in 0..(2 * Real.pi), (2 * Complex.cos (t : ℂ))^m) =
       circleIntegral F 0 1 / I ∧
     circleIntegral F 0 1 / I =
       if 2 * (m / 2) = m then (2 * (Real.pi : ℂ)) * (m.choose (m / 2) : ℂ) else 0) := by sorry
end OMA.S_mo_141739
