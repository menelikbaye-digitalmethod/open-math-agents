import Mathlib
/-! # Non-snc locus relative to a smooth morphism
https://mathoverflow.net/questions/285482

Homogeneous-coordinate counterexample for B=0, projection P¹ × P² → P² and the complete system O(1,1). The six coefficients are arbitrary on the principal open where the first two columns have nonzero determinant. In the two standard fiber charts the equations are A+uB and uA+B. Failure of relative snc in relative dimension one means a zero with vanishing fiber derivative. We identify the resulting projective locus by giving all its homogeneous representatives: it is one point of the affine plane z=1, hence codimension two, not a divisor.
-/
namespace OMA.S_mo_285482
abbrev V := Fin 3 → ℂ
def form (a x : V) := a 0*x 0 + a 1*x 1 + a 2*x 2
def minor (a b : V) := a 0*b 1-a 1*b 0
def bad (a b x : V) : Prop := ∃ u : ℂ, (form a x + u*form b x = 0 ∧ form b x = 0) ∨ (u*form a x + form b x = 0 ∧ form a x = 0)
theorem main : (∃ a b : V, minor a b ≠ 0) ∧ ∀ a b : V, minor a b ≠ 0 → ∃ p q : ℂ, ∀ x : V, x ≠ 0 → (bad a b x ↔ ∃ t : ℂ, t ≠ 0 ∧ x = t • ![p,q,1]) := by sorry
end OMA.S_mo_285482
