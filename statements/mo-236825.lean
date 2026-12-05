import Mathlib
/-! # Rational normal curves on quadrics
https://mathoverflow.net/questions/236825

A sufficient condition in all dimensions and ranks, in projective frame coordinates. Any r+2 points in linear general position can be taken to the r+1 coordinate vertices and the all-ones point by a projective change of coordinates. A quadric through the vertices has only mixed terms, stored here in an ordered coefficient table with zero diagonal. The hypothesis `hu` says that the last point is on the quadric. The additional condition is the existence of distinct scalars `a i` satisfying the displayed residue equations. These are scalar equations in the coefficients of the given quadric, not a hypothesis asserting existence of a curve.

The conclusion gives a degree-r homogeneous parametrization by homogenizing `f` to degree r. Its value at infinity is the vector of degree-r coefficients, hence the all-ones point. Its values at the distinct `a i` are nonzero multiples of the coordinate vertices. Linear independence of r+1 polynomials of degree at most r means that the parametrization is a projective transform of the degree-r Veronese parametrization, i.e. a rational normal curve. Over an infinite field, the vanishing on all finite parameters is a polynomial identity, so the whole curve is on the quadric. In particular the criterion applies over algebraically closed fields and to rank-three quadrics; it does not assert the special twisted-cubic iff criterion.
-/
namespace OMA.S_mo_236825
open Polynomial
abbrev I (r : ℕ) := Fin (r+1)
def quad {K : Type*} [Field K] {r : ℕ} (b : I r → I r → K) (x : I r → K) := ∑ i, ∑ j, b i j * x i * x j

theorem main : ∀ {K : Type*} [Field K] [Infinite K] {r : ℕ}, 3 ≤ r → ∀ (b : I r → I r → K), (∀ i, b i i = 0) → quad b (fun _ => 1) = 0 → ∀ (a : I r → K), Function.Injective a → (∀ i, ∑ j, (b i j + b j i) / (a i - a j) = 0) → ∃ f : I r → K[X], LinearIndependent K f ∧ (∀ i, (f i).natDegree ≤ r ∧ (f i).coeff r = 1) ∧ (∀ i, (f i).eval (a i) ≠ 0 ∧ ∀ j, j ≠ i → (f j).eval (a i) = 0) ∧ (∀ t, quad b (fun i => (f i).eval t) = 0) ∧ quad b (fun i => (f i).coeff r) = 0 := by sorry
end OMA.S_mo_236825
