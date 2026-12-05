import Mathlib

/-! # Regular holonomic D-modules
https://mathoverflow.net/questions/303320

Counterexample in the identity-inclusion case Y=X=A¹ over ℂ (so minimal extension does nothing). A coefficient a specifies the free rank-one connection d+a dx, automatically flat on a curve. Its D-submodules are exactly the ideals stable under the covariant derivative. Regular singularity at infinity means existence of a logarithmic lattice: in a rational frame (p/q)e the coefficient a+p'/p-q'/q must be O(1/x) (use t=1/x and dt/t=-dx/x). Clearing denominators, this says the numerator of x times the coefficient has degree at most the denominator's degree. -/
namespace OMA.S_mo_303320
open Polynomial

def SimpleConn (a : ℂ[X]) : Prop := ∀ I : Ideal ℂ[X], (∀ f ∈ I, derivative f + a*f ∈ I) → I = ⊥ ∨ I = ⊤

def LogAtInfinity (a : ℂ[X]) : Prop := ∃ p q : ℂ[X], p ≠ 0 ∧ q ≠ 0 ∧ (X * (a*p*q + derivative p*q - p*derivative q)).degree ≤ (p*q).degree

theorem main : ∃ a : ℂ[X], SimpleConn a ∧ ¬ LogAtInfinity a := by sorry
end OMA.S_mo_303320
