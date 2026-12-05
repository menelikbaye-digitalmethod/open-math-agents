import Mathlib

namespace OMA.S_arxiv_2312_09962

open MeasureTheory ProbabilityTheory
open scoped BigOperators

private abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
private abbrev Poly (d : ℕ) := MvPolynomial (Fin (d + 1)) ℝ

private def sphere (d : ℕ) : Set (Ambient d) :=
  Metric.sphere 0 1

private def isHarmonicOfDegree {d : ℕ} (ℓ : ℕ) (p : Poly d) : Prop :=
  p.IsHomogeneous ℓ ∧ (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) = 0

private noncomputable def evalPoly {d : ℕ} (p : Poly d) (x : Ambient d) : ℝ :=
  MvPolynomial.eval (fun i => x i) p

/-- Restrictions of degree-`ℓ` homogeneous harmonic polynomials give
the degree-`ℓ` spherical eigenspace. Use sphere area for the inner product. -/
private def isHarmonicBasis {d n : ℕ} (ℓ : ℕ) (Y : Fin n → Poly d) : Prop :=
  (∀ i, isHarmonicOfDegree ℓ (Y i)) ∧
  (∀ i j, (∫ x in sphere d, evalPoly (Y i) x * evalPoly (Y j) x
      ∂(Measure.hausdorffMeasure (d : ℝ))) = if i = j then 1 else 0) ∧
  (∀ p : Poly d, isHarmonicOfDegree ℓ p →
    ∃ c : Fin n → ℝ, ∑ i, MvPolynomial.C (c i) * Y i = p)

private noncomputable def nodalVolume {d n : ℕ} (Y : Fin n → Poly d)
    (a : Fin n → ℝ) : ℝ :=
  (Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)
    {x ∈ sphere d | (∑ i, a i * evalPoly (Y i) x) = 0}).toReal

/-- A common positive coefficient scale leaves all zeros unchanged,
so standard Gaussian coefficients give the same nodal volume law. -/
private noncomputable def gaussianCoefficients (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- Marinucci, Rossi, and Todino, arXiv:2312.09962, after (1.2).
In dimension at least three the conjectured sharpness of the variance
bound is the matching lower bound for random spherical harmonics. -/
theorem main :
    ∀ d : ℕ, 3 ≤ d → ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, 0 < L ∧
      ∀ ℓ : ℕ, L ≤ ℓ → ∀ n : ℕ, 0 < n → ∀ Y : Fin n → Poly d,
        isHarmonicBasis ℓ Y →
          c / (ℓ : ℝ) ^ (d - 2) ≤ variance (nodalVolume Y) (gaussianCoefficients n) := by
  sorry

end OMA.S_arxiv_2312_09962
