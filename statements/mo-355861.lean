import Mathlib

/-!
# What is the most general formulation of Gauss's circle problem?

Source: https://mathoverflow.net/questions/355861
Credit: @zarnab222-dev

The source states that by using a simple geometry of numbers argument one gets
#{(x,y) in Z^2 : x^2 + y^2 <= R^2} = pi R^2 + O(R)   (1),
before asking about generalisations of the circle problem.
This states (1): there is a constant C with |N(R) - pi R^2| <= C R for all real R >= 1, where N(R)
counts the integer points (x, y) with x^2 + y^2 <= R^2. These points have |x|, |y| <= R, so they are
counted inside the box [-ceil R, ceil R]^2.
-/

namespace OMA.S_mo_355861

/-- The number of integer points in the closed disc of radius `R` centred at the origin. -/
noncomputable def latticeCount (R : ℝ) : ℕ :=
  ((Finset.Icc (-⌈R⌉) ⌈R⌉ ×ˢ Finset.Icc (-⌈R⌉) ⌈R⌉).filter
    (fun p : ℤ × ℤ => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2)).card

theorem main : ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
    |(latticeCount R : ℝ) - Real.pi * R ^ 2| ≤ C * R := by
  sorry

end OMA.S_mo_355861
