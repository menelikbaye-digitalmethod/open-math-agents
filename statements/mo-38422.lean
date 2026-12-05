import Mathlib
/-! # Relation between entire function of exponential type and exponential polynomials
https://mathoverflow.net/questions/38422

A sampling uniqueness theorem: a square-integrable spectrum on a band of width T is determined by the inverse-transform samples on the reciprocal lattice. We use normalized measure and the fundamental interval [a,a+T]. -/
namespace OMA.S_mo_38422
open MeasureTheory
noncomputable def signal {T : ℝ} [Fact (0 < T)] (a : ℝ) (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) (x : ℝ) : ℂ :=
 (T : ℂ)⁻¹ * ∫ t in a..a+T, Complex.exp (2 * Real.pi * Complex.I * x * t) * f (t : AddCircle T)
theorem main : ∀ (T : ℝ) [Fact (0 < T)] (a : ℝ) (f g : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))),
 (∀ n : ℤ, signal a f (n / T) = signal a g (n / T)) → ∀ x : ℝ, signal a f x = signal a g x := by sorry
end OMA.S_mo_38422
