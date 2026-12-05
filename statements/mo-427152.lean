import Mathlib

/-! # Question about the second order linear elliptic PDE on closed manifold
Source: https://mathoverflow.net/questions/427152

Test the proposed equivalence of solvability on closed flat circles ℝ / Lℤ.
Smooth scalar functions on these circles are represented by their smooth periodic lifts;
the Laplace operator in arclength is the second derivative.
-/
namespace OMA.S_mo_427152

open scoped ContDiff

def CircleSmooth (L : ℝ) (u : ℝ → ℝ) : Prop := ContDiff ℝ ∞ u ∧ Function.Periodic u L

theorem main : ∀ L : ℝ, 0 < L → ∀ B C f : ℝ → ℝ,
    CircleSmooth L B → CircleSmooth L C → CircleSmooth L f → (∀ x, C x < 0) →
    ((∃ u, CircleSmooth L u ∧ ∀ x, deriv (deriv u) x + B x * deriv u x + C x * u x = f x) ↔
     (∃ v, CircleSmooth L v ∧ ∀ x, deriv (deriv v) x = f x)) := by sorry

end OMA.S_mo_427152
