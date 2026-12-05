import Mathlib
/-! # Can non-reduced fibers appear over a subset of codimension ≥ 2?
https://mathoverflow.net/questions/383422

Affine counterexample (a,y,w,z) ↦ (a, y²w+az). After eliminating the first
coordinate each fiber is the indicated hypersurface in affine three-space.
The clauses certify its pure dimension two (nonempty nonconstant hypersurface),
relative Jacobian criterion off the origin, connectedness by explicit path
connectedness, and the double plane on the principal open w ≠ 0 of the central
fiber (its equation is a unit times the square of a coordinate).
-/
namespace OMA.S_mo_383422
abbrev V := ℂ × ℂ × ℂ
def F (a : ℂ) (p : V) : ℂ := p.1^2*p.2.1 + a*p.2.2
def fib (a b : ℂ) : Set V := {p | F a p = b}
theorem main : (∀ a b : ℂ, (fib a b).Nonempty ∧ ∃ p : V, F a p ≠ b) ∧
 (∀ a b : ℂ, (a,b) ≠ (0,0) → ∀ p ∈ fib a b,
 (2*p.1*p.2.1 ≠ 0 ∨ p.1^2 ≠ 0 ∨ a ≠ 0)) ∧
 (∀ a b : ℂ, IsPathConnected (fib a b)) ∧
 ((∃ p ∈ fib 0 0, p.2.1 ≠ 0) ∧ ∀ p : V, p.2.1 ≠ 0 →
 F 0 p = p.2.1*p.1^2 ∧ (p ∈ fib 0 0 ↔ p.1 = 0)) := by sorry
end OMA.S_mo_383422
