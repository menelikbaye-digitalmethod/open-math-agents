import Mathlib

namespace OMA.S_mo_321849

/-- Source: https://mathoverflow.net/questions/321849
A nongeneral hyperplane can give a nonreduced intersection even for a smooth
conic: the tangent line to the parabola y=x² at the origin has local model
C[x]/(x²), in which x is nonzero but x²=0. The displayed ring calculation
formalizes this nilpotent; the projective-conic/affine-chart identification
and the general-hyperplane theorem are not formalized. -/
theorem main :
    let I : Ideal (Polynomial ℂ) := Ideal.span {Polynomial.X^2}
    let x := Ideal.Quotient.mk I Polynomial.X
    x ≠ 0 ∧ x^2 = 0 := by
  sorry

end OMA.S_mo_321849