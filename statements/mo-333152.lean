import Mathlib

/-! Birational inversion of the elliptic map in MathOverflow 333152, and direct
construction of its Weierstrass equation from the radical model. We work over
the generic field ℚ(p,q). The variable t is transcendental over this field.
The two curves are represented by their generic coordinates. Their identical
polynomial relations identify the source's eliminated plane curve. A polynomial
gcd recovers the coordinates of the specific map printed in the question.
Source: https://mathoverflow.net/questions/333152
Contributed by @ihor-sokoliuk. -/

namespace OMA.S_mo_333152

noncomputable section

abbrev K := RatFunc (RatFunc ℚ)
abbrev Ω := AlgebraicClosure (RatFunc K)
abbrev Poly := Polynomial Ω

def p : Ω := algebraMap K Ω (RatFunc.C (RatFunc.X : RatFunc ℚ))
def q : Ω := algebraMap K Ω (RatFunc.X : K)
def t : Ω := algebraMap (RatFunc K) Ω RatFunc.X
def disc : Ω := 4*p^3 + 27*q^2
def height : Ω := 27*p^3 + 729*q^2/4

/-- An ordering of the three generic roots and one choice of each cube root. -/
def radicalData (x y : Fin 3 → Ω) : Prop :=
  Function.Injective x ∧ (∀ i, x i ^ 3 + p*x i + q = 0) ∧
    ∀ i, y i ^ 3 = t - x i

def radicalV (y : Fin 3 → Ω) := (y 0 + y 1 + y 2)^3

/-- Numerators use a common factor 18 to clear the source's rational constants. -/
def denom : Poly :=
  let T := (Polynomial.X : Poly)
  let P := Polynomial.C p
  let J := Polynomial.C disc
  18*T*(T^6 + 9*P*T^5 + 81*P^2*T^4 + 54*J*T^3 + 243*P*J*T^2 + 729*J^2)

def uLinear : Poly :=
  let T := (Polynomial.X : Poly)
  let P := Polynomial.C p
  let J := Polynomial.C disc
  2*T^6 - 18*P*T^5 - 54*J*T^3 + 972*P*J*T^2 - 2916*J^2

def uConst : Poly :=
  let T := (Polynomial.X : Poly)
  let Q := Polynomial.C q
  (-243 : Poly)*Q*T^6 - 2187*Polynomial.C p*Q*T^5 - 6561*Q*Polynomial.C disc*T^3

def vLinear : Poly :=
  let T := (Polynomial.X : Poly)
  let P := Polynomial.C p
  let J := Polynomial.C disc
  let w := 2*T^6 + 36*P*T^5 - 54*J*T^3 - 1944*P*J*T^2 - 2916*J^2
  let m := T^5 + 12*P*T^4 + 54*P^2*T^3 + 27*J*T^2 - 162*P*J*T
  3*(uLinear - w + 18*T*m)

def vConst : Poly :=
  let T := (Polynomial.X : Poly)
  let Q := Polynomial.C q
  let J := Polynomial.C disc
  let w := 243*Q*T^6 + 6561*Q*J*T^3
  let m := 729*Q*T^5 + 19683*Q*J*T^2
  3*(uConst - w + T*m)

def mapU (d e : Ω) := (uLinear.eval d * e + uConst.eval d) / denom.eval d
def mapV (d e : Ω) := (vLinear.eval d * e + vConst.eval d) / denom.eval d

/-- The square-free gcd remaining after removing components at base points.
The first eliminant has degree 15, so the 15th power suffices for saturation. -/
def inversePolynomial (u v : Ω) : Poly := by
  classical
  let z := Polynomial.C u * denom - uConst
  let r := z^2 - uLinear^2 * (Polynomial.X^3 + Polynomial.C height)
  let s := uLinear * (Polynomial.C v * denom - vConst) - vLinear * z
  let h := EuclideanDomain.gcd r s
  let h' := h / EuclideanDomain.gcd h ((uLinear*denom)^15)
  exact h' / EuclideanDomain.gcd h' (Polynomial.derivative h')

def inverseD (u v : Ω) :=
  let h := inversePolynomial u v
  (-(h.coeff 0) / h.coeff 1)

def inverseE (u v : Ω) :=
  let d := inverseD u v
  (u * denom.eval d - uConst.eval d) / uLinear.eval d

def generated (u v : Ω) := IntermediateField.adjoin K ({u,v} : Set Ω)

def samePlaneRelations (u v a b : Ω) : Prop :=
  ∀ F : MvPolynomial (Fin 2) K,
    MvPolynomial.aeval ![u,v] F = 0 ↔ MvPolynomial.aeval ![a,b] F = 0

/-- Coefficient of X² in (a+bX+X²)³ modulo X³+pX+q. -/
def cubic (a b : Ω) :=
  3*a^2 + 3*a*b^2 - 3*p*(a+b^2) - 3*b*q + p^2

/-- Constant and linear coefficients of the same cubic remainder. -/
def remConst (a b : Ω) :=
  a^3 - 6*a*b*q - b^3*q + 3*b*p*q + q^2

def remLinear (a b : Ω) :=
  3*a^2*b - 6*a*b*p - 3*a*q - b^3*p - 3*b^2*q + 3*b*p^2 + 2*p*q

def modelD (a b : Ω) := 9*(a+b^2) - 3*p
def modelE (a b : Ω) := 27*(a+b^2)*b + 27*q/2
def recoverB (d e : Ω) := (2*e-27*q)/(6*(d+3*p))
def recoverA (d e : Ω) := (d+3*p)/9 - (recoverB d e)^2

/-- Invert the given map on generic coordinates, then build a Weierstrass
model directly from interpolation of the three chosen cube roots. -/
theorem main :
    ((∃ x y : Fin 3 → Ω, radicalData x y) ∧ (∃ e : Ω, e^2 = t^3 + height)) ∧
    (∀ (x y : Fin 3 → Ω) (e : Ω), radicalData x y → e^2 = t^3 + height →
      let u := mapU t e
      let v := mapV t e
      denom.eval t ≠ 0 ∧ uLinear.eval t ≠ 0 ∧
      samePlaneRelations u v t (radicalV y) ∧
      (inversePolynomial u v).natDegree = 1 ∧
      inverseD u v = t ∧ inverseE u v = e ∧ generated u v = generated t e) ∧
    (∀ x y : Fin 3 → Ω, radicalData x y →
      ∃ a b c : Ω, c ≠ 0 ∧ (∀ i, y i = c*(a + b*x i + x i^2)) ∧
        cubic a b = 0 ∧ remLinear a b ≠ 0 ∧
        t = -(remConst a b) / remLinear a b ∧
        radicalV y = -(3*a - 2*p)^3 / remLinear a b ∧
        let d := modelD a b
        let e := modelE a b
        d + 3*p ≠ 0 ∧ e^2 = d^3 + height ∧
        recoverA d e = a ∧ recoverB d e = b ∧
        generated t (radicalV y) = generated d e) := by
  sorry

end
end OMA.S_mo_333152
