import Mathlib

/-!
# Finite-dimensional quadrature for the Gaussian Gibbs integrals

Source: https://mathoverflow.net/questions/129103

The first formula allows an arbitrary joint probability law. The second
uses independent coordinates with common law μ and integrates out all but
the two distinguished coordinates. For centered Gaussian coordinates of
variance n, take w(x)=exp(-b*x). The off-diagonal numerator is
exp((λ/n)*x*y-b*(x+y)), and the diagonal numerator is exp((λ/n)*x²-2*b*x).
The two formulas concern nonnegative integrals and allow an infinite answer.
-/

namespace OMA.S_mo_129103

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable def damp (t z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(z*t)))

noncomputable def reciprocalSquare (z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / z^2)

abbrev Coordinates (m : ℕ) := (ℝ × ℝ) × (Fin m → ℝ)

noncomputable def partitionSum (m : ℕ) (w : ℝ → ℝ) (x : Coordinates m) : ℝ :=
  w x.1.1 + w x.1.2 + ∑ i, w (x.2 i)

noncomputable def iidLaw (m : ℕ) (μ : Measure ℝ) : Measure (Coordinates m) :=
  (μ.prod μ).prod (Measure.pi fun _ : Fin m => μ)

/-- The Laplace transform identity applies to the original correlated law as well. -/
def JointFormula : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → ℝ≥0∞) (Z : Ω → ℝ), Measurable H → Measurable Z → (∀ x, 0 < Z x) →
    (∫⁻ x, H x * reciprocalSquare (Z x) ∂P) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * ∫⁻ x, H x * damp t (Z x) ∂P

/-- The actual two numerators for a centered Gaussian with covariance nC,
in the dimension 2^n from the question. The Boolean selects the diagonal term. -/
def CorrelatedGaussianFormula : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (C : Matrix (Fin (2^n)) (Fin (2^n)) ℝ),
    C.PosDef → ∀ (b ell : ℝ) (diagonal : Bool),
    let E := EuclideanSpace ℝ (Fin (2^n))
    let P := ProbabilityTheory.multivariateGaussian (0 : E) ((n : ℝ) • C)
    let Z := fun x : E => ∑ i, Real.exp (-b * x i)
    let H := fun x : E => ENNReal.ofReal (Real.exp
      (if diagonal then ell/(n:ℝ)*(x 0)^2-2*b*x 0
       else ell/(n:ℝ)*x 0*x 1-b*(x 0+x 1)))
    (∫⁻ x, H x * reciprocalSquare (Z x) ∂P) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * ∫⁻ x, H x * damp t (Z x) ∂P

/-- In m+2 iid coordinates the right side involves only scalar integrals. -/
def IndependentFormula : Prop :=
  ∀ (m : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (w : ℝ → ℝ)
    (H : ℝ × ℝ → ℝ≥0∞), Measurable w → (∀ x, 0 < w x) → Measurable H →
    (∫⁻ x, H x.1 * reciprocalSquare (partitionSum m w x) ∂iidLaw m μ) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t *
        (∫⁻ x, ∫⁻ y, H (x,y) * damp t (w x + w y) ∂μ ∂μ) *
        (∫⁻ v, damp t (w v) ∂μ)^m

/-- The iid Gaussian specialization from the question. The one-coordinate
diagonal numerator allows one further integration to be absorbed in the power. -/
def GaussianFormula : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (b ell : ℝ),
    let m := 2^n - 2
    let μ := ProbabilityTheory.gaussianReal 0 (n : ℝ≥0)
    let a := ell / (n : ℝ)
    let w := fun v : ℝ => Real.exp (-b*v)
    let h := fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (a*z.1*z.2-b*(z.1+z.2)))
    let j := fun v : ℝ => ENNReal.ofReal (Real.exp (a*v^2-2*b*v))
    let L := fun t => ∫⁻ v, damp t (w v) ∂μ
    (∫⁻ x, h x.1 * reciprocalSquare (partitionSum m w x) ∂iidLaw m μ) =
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t *
        (∫⁻ x, ∫⁻ y, h (x,y) * damp t (w x + w y) ∂μ ∂μ) * L t ^ m) ∧
    (∫⁻ x, j x.1.1 * reciprocalSquare (partitionSum m w x) ∂iidLaw m μ) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t *
        (∫⁻ x, j x * damp t (w x) ∂μ) * L t ^ (m+1)

theorem main : JointFormula ∧ CorrelatedGaussianFormula ∧ IndependentFormula ∧ GaussianFormula := by
  sorry

end OMA.S_mo_129103
