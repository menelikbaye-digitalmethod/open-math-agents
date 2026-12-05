import Mathlib

/-!
# Closed-form expression for a spherical integral

Source: https://mathoverflow.net/questions/492695
Credit: @harryxo

For unit vectors u and v in real N-dimensional space and n, m ∈ ℕ, the
question asks for a closed form for the integral of
(1 + ⟪u, x⟫)^n (1 + ⟪v, x⟫)^m over the unit sphere.

Formalization notes
* The measure is `volume.toSphere` on the unit sphere of Euclidean space.
  It is the ordinary unnormalized surface measure induced by Lebesgue measure.
* The finite sum uses the coefficients of the product of the two indicated
  powers of affine linear polynomials. A monomial with coordinate exponents
  d has its integral expressed as the product of one-dimensional Gaussian
  moments divided by the radial Gamma factor.
* The model includes N = 1, where the sphere consists of the two points of
  norm one, and includes exponent zero. `main` states that the displayed
  finite Gamma-function expression agrees with the integral.
-/

namespace OMA.S_mo_492695

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev UnitSphere (N : ℕ) := Metric.sphere (0 : Space N) 1

/-- The polynomial obtained from the coordinate expressions of the two inner products. -/
noncomputable def integrandPolynomial {N : ℕ} (u v : Space N) (n m : ℕ) :
    MvPolynomial (Fin N) ℝ :=
  (1 + ∑ i, MvPolynomial.C (u i) * MvPolynomial.X i) ^ n *
  (1 + ∑ i, MvPolynomial.C (v i) * MvPolynomial.X i) ^ m

/-- The k-th moment of the unnormalized weight exp(−x²) on the real line. -/
noncomputable def gaussianMoment (k : ℕ) : ℝ :=
  (1 + (-1 : ℝ) ^ k) * ((1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2))

/-- The monomial contribution per unit coefficient, in dimension N. -/
noncomputable def sphereMoment {N : ℕ} (d : Fin N →₀ ℕ) : ℝ :=
  (∏ i, gaussianMoment (d i)) /
    ((1 / 2) * Real.Gamma (((N : ℝ) + ∑ i, (d i : ℝ)) / 2))

theorem main : ∀ (N : ℕ), 0 < N → ∀ (u v : UnitSphere N) (n m : ℕ),
    let p := integrandPolynomial (u : Space N) (v : Space N) n m
    (∫ x : UnitSphere N, (1 + ⟪(u : Space N), (x : Space N)⟫) ^ n *
      (1 + ⟪(v : Space N), (x : Space N)⟫) ^ m ∂(volume : Measure (Space N)).toSphere) =
    ∑ d ∈ p.support, p.coeff d * sphereMoment d := by
  sorry

end OMA.S_mo_492695
