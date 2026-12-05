import Mathlib

/-!
# Primitive integer points on a plane quartic

Can one choose a squarefree binary quartic F, a nonzero integral linear
form h relatively prime to F, and an integer k so that infinitely many
coprime pairs (x,y) extend to integral solutions of F(x,y) = k h(x,y)² z²?

Source: https://mathoverflow.net/questions/474396
Formalization: @CBaquero
-/

namespace OMA.S_mo_474396

open MvPolynomial

/-- Pairs of integer coordinates that extend to an integral solution.
The set counts a pair once even if there are several choices of z. -/
def pairs (F : MvPolynomial (Fin 2) ℤ) (a b k : ℤ) : Set (ℤ × ℤ) :=
  {p | ∃ z : ℤ, eval ![p.1, p.2] F = k * (a * p.1 + b * p.2)^2 * z^2}

/-- The question asks first for coprime coordinates. Its suggested relaxation
replaces the condition on the gcd by a fixed upper bound on the same gcd. -/
theorem main :
    ∃ (F : MvPolynomial (Fin 2) ℤ) (a b k : ℤ),
      F.IsHomogeneous 4 ∧ F.totalDegree = 4 ∧ Squarefree F ∧
      (a ≠ 0 ∨ b ≠ 0) ∧ IsRelPrime F (C a * X 0 + C b * X 1) ∧
      {p ∈ pairs F a b k | Int.gcd p.1 p.2 = 1}.Infinite := by
  sorry

end OMA.S_mo_474396
