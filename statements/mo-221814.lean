import Mathlib
/-! # Schubert Calculus for the Full Flags
https://mathoverflow.net/questions/221814

For SU(3)/T² use the integral coinvariant presentation, eliminating the third
Chern root by x₃ = -x-y. The other elementary symmetric relations then give
x²+xy+y² = x³ = 0. The Schubert polynomials in one-line order
123,213,132,312,231,321 are 1,x,x+y,x²,xy,x²y.
-/
namespace OMA.S_mo_221814
abbrev P := MvPolynomial (Fin 2) ℤ
noncomputable def X : P := MvPolynomial.X 0
noncomputable def Y : P := MvPolynomial.X 1
noncomputable def J : Ideal P := Ideal.span {X^2 + X*Y + Y^2, X^3}
abbrev A := P ⧸ J
noncomputable def x : A := Ideal.Quotient.mk J X
noncomputable def y : A := Ideal.Quotient.mk J Y
/-- Products of all unordered pairs of positive-degree Schubert classes. -/
theorem main : let a := x; let b := x+y; let c := x^2; let d := x*y; let t := x^2*y;
    a*a = c ∧ a*b = c+d ∧ b*b = d ∧ a*c = 0 ∧ a*d = t ∧ b*c = t ∧ b*d = 0 ∧
    a*t = 0 ∧ b*t = 0 ∧ c*c = 0 ∧ c*d = 0 ∧ d*d = 0 ∧ c*t = 0 ∧ d*t = 0 ∧ t*t = 0 := by sorry
end OMA.S_mo_221814
