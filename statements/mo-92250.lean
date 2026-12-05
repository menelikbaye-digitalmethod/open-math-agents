import Mathlib

/-! # Are there ways to make low degree checks for enumerative formulas except for curves in CP^2?
https://mathoverflow.net/questions/92250

On P¹ × P¹ with L = O(1,1), d=1, δ=3. Two general points have distinct projections on each factor, so separate projective coordinate changes put them at ((1:0),(1:0)) and ((0:1),(0:1)). The complete sections are bilinear forms, with coefficient lists (a,b,c,d) in row order. We show the nodal count is two: the singular sections through the points are precisely the nonzero multiples of the two cross monomials. Each monomial cuts out two distinct ruling lines meeting transversely at one point (local equation uv=0). -/
namespace OMA.S_mo_92250

def Singular (a b c d : ℂ) : Prop := ∃ x y u v : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ (u ≠ 0 ∨ v ≠ 0) ∧ a*u+b*v=0 ∧ c*u+d*v=0 ∧ a*x+c*y=0 ∧ b*x+d*y=0

theorem main : ∀ a b c d : ℂ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
    ((a=0 ∧ d=0 ∧ Singular a b c d) ↔
      (a=0 ∧ b≠0 ∧ c=0 ∧ d=0) ∨ (a=0 ∧ b=0 ∧ c≠0 ∧ d=0)) := by sorry
end OMA.S_mo_92250
