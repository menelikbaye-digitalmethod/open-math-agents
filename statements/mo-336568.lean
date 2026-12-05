import Mathlib

/-! # Are torsion-free rank 1 modules over integral schemes line bundles?
Source: https://mathoverflow.net/questions/336568 -/

namespace OMA.S_mo_336568

/-- The ideal `(2,X)` on the affine line over `ℤ` has rank one but does not define
 a line bundle. On an affine scheme a line bundle corresponds to a finite projective
 module of rank one. -/
theorem main :
    let R := Polynomial ℤ
    let I : Ideal R := Ideal.span {Polynomial.C 2, Polynomial.X}
    Module.Finite R I ∧ Module.IsTorsionFree R I ∧ Module.rank R I = 1 ∧
      ¬ Module.Projective R I := by sorry

end OMA.S_mo_336568
