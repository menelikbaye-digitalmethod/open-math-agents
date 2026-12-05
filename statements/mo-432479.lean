import Mathlib

/-!
# Integrating a rational function from its coefficients

Source: https://mathoverflow.net/questions/432479 (Troshkin Michael)
Credit: @parton69

Normalize both polynomials by the leading coefficient of the denominator.
Find the monic upper- and lower-half-plane factors by matching coefficients.
The half-plane conditions select the unique solution of the factor equations.
Each condition can be written as a real polynomial nonvanishing test using
real and imaginary coefficient coordinates. Once the factors are fixed,
coefficient matching for the two bounded numerators is a linear system.
The value is read from one coefficient of its upper-half-plane numerator.

This makes "in terms of only coefficients" precise by a uniquely solvable
algebraic prescription with a half-plane selection condition. The statement
covers all degrees allowed in the question, including repeated complex roots.
-/

namespace OMA.S_mo_432479

open Polynomial MeasureTheory

def MonicFactorPair (q : ℂ[X]) (f : ℂ[X] × ℂ[X]) : Prop :=
  f.1.Monic ∧ f.2.Monic ∧ f.1 * f.2 = q ∧
  (∀ z, f.1.IsRoot z → 0 < z.im) ∧ (∀ z, f.2.IsRoot z → z.im < 0)

def BoundedNumeratorPair (p : ℂ[X]) (f a : ℂ[X] × ℂ[X]) : Prop :=
  a.1.degree < f.1.degree ∧ a.2.degree < f.2.degree ∧ a.1 * f.2 + a.2 * f.1 = p

noncomputable def normalized (q p : ℝ[X]) : ℂ[X] :=
  C ((q.leadingCoeff : ℂ)⁻¹) * p.map Complex.ofRealHom

abbrev CoefficientData := (ℂ[X] × ℂ[X]) × (ℂ[X] × ℂ[X])

def HasCoefficientData (p q : ℝ[X]) (d : CoefficientData) : Prop :=
  MonicFactorPair (normalized q q) d.1 ∧ BoundedNumeratorPair (normalized q p) d.1 d.2

noncomputable def coefficientValue (d : CoefficientData) : ℝ :=
  -(2 * Real.pi) * (d.2.1.coeff (d.1.1.natDegree - 1)).im

theorem main : ∀ (p q : ℝ[X]), p.degree + 2 ≤ q.degree → (∀ x : ℝ, q.eval x ≠ 0) →
    (∃! d, HasCoefficientData p q d) ∧
      ∀ d, HasCoefficientData p q d →
        Integrable (fun x : ℝ => p.eval x / q.eval x) ∧
          (∫ x : ℝ, p.eval x / q.eval x) = coefficientValue d := by
  sorry

end OMA.S_mo_432479
