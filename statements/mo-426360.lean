import Mathlib

open MeasureTheory Set Filter Polynomial
open scoped Topology Interval

namespace OMA.S_mo_426360

noncomputable def phase (s : ℝ) : ℂ := Complex.exp (Complex.I*(s : ℂ))

noncomputable def radialNumerator : ℕ → Polynomial ℂ
  | 0 => C (-Complex.I)
  | n+1 =>
      let P := radialNumerator n
      C (1/2) * (X * (C Complex.I * P + P.derivative) - C (2*(n : ℂ)+1) * P)

noncomputable def radialDerivative (n : ℕ) (y : ℝ) : ℂ :=
  let s := Real.sqrt y
  phase s * (radialNumerator n).eval (s : ℂ)*((s : ℂ)⁻¹)^(2*n+1)

noncomputable def sphericalHankel (n : ℕ) (s : ℝ) : ℂ :=
  (-2*(s : ℂ))^n * iteratedDeriv n (radialDerivative 0) (s^2)

noncomputable def expPrimitiveAux : ℕ → Polynomial ℂ → Polynomial ℂ
  | 0, _ => 0
  | n+1, P => C (-Complex.I)*P + C Complex.I * expPrimitiveAux n P.derivative

noncomputable def expPrimitive (P : Polynomial ℂ) : Polynomial ℂ :=
  expPrimitiveAux (P.natDegree+1) P

noncomputable def expEndpoint (P : Polynomial ℂ) (s : ℝ) : ℂ :=
  phase s * (expPrimitive P).eval (s : ℂ)

noncomputable def evaluateRadial : ℕ → Polynomial ℂ → ℝ → ℝ → ℂ
  | 0, P, l, u => -2*Complex.I * (expEndpoint (P.comp (X^2)) u - expEndpoint (P.comp (X^2)) l)
  | n+1, P, l, u =>
      P.eval ((u : ℂ)^2)*radialDerivative n (u^2) -
      P.eval ((l : ℂ)^2)*radialDerivative n (l^2) -
      evaluateRadial n P.derivative l u

noncomputable def legendreCoeff (n m j : ℕ) : ℂ :=
  (-1)^j * ((2*n-2*j).factorial : ℂ) /
    (2^n * (j.factorial : ℂ) * ((n-j).factorial : ℂ) * ((n-m-2*j).factorial : ℂ))

noncomputable def legendreDerivative (n m : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range ((n-m)/2+1), C (legendreCoeff n m j) * X^(n-m-2*j)

noncomputable def associatedLegendre (n m : ℕ) (x : ℝ) : ℂ :=
  (-1 : ℂ)^m * (Real.sqrt (1-x^2) : ℂ)^m * (legendreDerivative n m).eval (x : ℂ)

noncomputable def axisLift (n m : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range ((n-m)/2+1), C (legendreCoeff n m j) * X^j * P^(n-m-2*j)

noncomputable def argSq (a b t : ℝ) : ℝ := a^2+b^2+2*a*b*t

noncomputable def transversePoly (a b : ℝ) : Polynomial ℂ :=
  C ((2*(a : ℂ)*(b : ℂ))⁻¹)*(X-C ((a : ℂ)^2+(b : ℂ)^2))

noncomputable def axialPoly (a b : ℝ) : Polynomial ℂ :=
  C ((2*(b : ℂ))⁻¹)*(X-C ((a : ℂ)^2-(b : ℂ)^2))

noncomputable def angularPoly (n l m : ℕ) (a b : ℝ) : Polynomial ℂ :=
  (1-(transversePoly a b)^2)^m * axisLift n m (axialPoly a b) *
    (legendreDerivative l m).comp (transversePoly a b)

noncomputable def hankelIntegrand (n l m : ℕ) (a b t : ℝ) : ℂ :=
  let s := Real.sqrt (argSq a b t)
  sphericalHankel n s * associatedLegendre n m ((a*t+b)/s) * associatedLegendre l m t

noncomputable def hankelIntegral (n l m : ℕ) (a b : ℝ) : ℂ :=
  ∫ t in (-1 : ℝ)..1, hankelIntegrand n l m a b t

noncomputable def elementaryValue (n l m : ℕ) (a b : ℝ) : ℂ :=
  ((-2 : ℂ)^n*(a : ℂ)^m/(2*(a : ℂ)*(b : ℂ))) *
    evaluateRadial n (angularPoly n l m a b) (b-a) (b+a)

theorem main : ∀ (n l m : ℕ) (a b : ℝ), m ≤ min n l → 0 < a → a < b →
    IntervalIntegrable (hankelIntegrand n l m a b) volume (-1) 1 ∧
      hankelIntegral n l m a b = elementaryValue n l m a b := by
  sorry

end OMA.S_mo_426360
