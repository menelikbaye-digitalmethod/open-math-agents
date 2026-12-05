import Mathlib

namespace OMA.S_mo_227959

open scoped BigOperators Matrix

abbrev Coordinates := Fin 2 → ℝ
abbrev Ambient := Fin 3 → ℝ

/-- The coordinate derivative in direction (i) on an open subset of (mathbb R^2). -/
noncomputable def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (f : Coordinates → E) (p : Coordinates) : E :=
  fderiv ℝ f p (Pi.single i 1)

noncomputable def tangent (X : Coordinates → Ambient) (i : Fin 2) :=
  partialDeriv i X

noncomputable def metric (X : Coordinates → Ambient) (p : Coordinates) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => tangent X i p ⬝ᵥ tangent X j p

/-- The inverse first fundamental form, expressed by the two-by-two adjugate formula. -/
noncomputable def inverseMetric (X : Coordinates → Ambient) (p : Coordinates)
    (i j : Fin 2) : ℝ :=
  let g := metric X p
  (!![g 1 1, -g 0 1; -g 1 0, g 0 0] : Matrix (Fin 2) (Fin 2) ℝ) i j / g.det

/-- The unit normal uses the orientation of the ordered coordinate tangent vectors. -/
noncomputable def gaussMap (X : Coordinates → Ambient) (p : Coordinates) : Ambient :=
  let w := crossProduct (tangent X 0 p) (tangent X 1 p)
  (Real.sqrt (w ⬝ᵥ w))⁻¹ • w

noncomputable def secondFundamentalForm (X : Coordinates → Ambient) (p : Coordinates) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => partialDeriv i (tangent X j) p ⬝ᵥ gaussMap X p

noncomputable def meanCurvature (X : Coordinates → Ambient) (p : Coordinates) : ℝ :=
  (∑ i, ∑ j, inverseMetric X p i j * secondFundamentalForm X p i j) / 2

/-- The Gaussian curvature is the determinant of the shape operator. -/
noncomputable def gaussianCurvature (X : Coordinates → Ambient) (p : Coordinates) : ℝ :=
  (secondFundamentalForm X p).det / (metric X p).det

/-- The Christoffel symbols are the coefficients of the tangential projection of
the second coordinate derivatives in the coordinate tangent basis. -/
noncomputable def christoffel (X : Coordinates → Ambient) (p : Coordinates)
    (i j k : Fin 2) : ℝ :=
  ∑ l, inverseMetric X p k l *
    (partialDeriv i (tangent X j) p ⬝ᵥ tangent X l p)

/-- The Laplace–Beltrami operator acting on the three ambient coordinate functions. -/
noncomputable def laplaceBeltrami (X f : Coordinates → Ambient) (p : Coordinates) : Ambient :=
  ∑ i, ∑ j, inverseMetric X p i j •
    (partialDeriv i (partialDeriv j f) p -
      ∑ k, christoffel X p i j k • partialDeriv k f p)

/-- MathOverflow 227959 asks for the Laplace–Beltrami identity for the Gauss map of a regular
surface parametrization. The open set supplies the chart domain, and the nonzero cross product
expresses regularity. Three derivatives suffice for all terms of the identity. -/
theorem main :
    ∀ (U : Set Coordinates), IsOpen U →
    ∀ (X : Coordinates → Ambient), ContDiffOn ℝ 3 X U →
    (∀ p ∈ U, crossProduct (tangent X 0 p) (tangent X 1 p) ≠ 0) →
    ∀ p ∈ U,
      laplaceBeltrami X (gaussMap X) p =
        (-2 : ℝ) • (∑ i, ∑ j, (inverseMetric X p i j *
          partialDeriv i (meanCurvature X) p) • tangent X j p) -
        (2 * (2 * meanCurvature X p ^ 2 - gaussianCurvature X p)) • gaussMap X p := by
  sorry

end OMA.S_mo_227959
