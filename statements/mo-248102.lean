import Mathlib
/-! # Geometric genus of the Kummer quartic pencil
https://mathoverflow.net/questions/248102

We express geometric genus zero by the stronger conclusion that the affine geometric generic fiber is polynomially isomorphic to the affine line. The three polynomial identities certify the map and its two inverses (the last identity is modulo the defining equation).
-/
namespace OMA.S_mo_248102
open Polynomial
 theorem main : ∀ (k : Type) [Field k] [CharP k 2] [PerfectField k],
  let F := AlgebraicClosure (RatFunc k)
  let t : F := algebraMap (RatFunc k) F RatFunc.X
  ∃ (a b : Polynomial F) (s : F) (h : MvPolynomial (Fin 2) F),
    b^2 + C (t^3)*b = a^4 + C (t^2)*a + C t ∧
    b + a^2 + C s*a = X ∧
    let x : MvPolynomial (Fin 2) F := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) F := MvPolynomial.X 1
    let u := y+x^2+MvPolynomial.C s*x
    aeval u a - x = h * (y^2 + MvPolynomial.C (t^3)*y - (x^4 + MvPolynomial.C (t^2)*x + MvPolynomial.C t)) := by sorry
end OMA.S_mo_248102
