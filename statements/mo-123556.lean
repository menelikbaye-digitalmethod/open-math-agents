import Mathlib

/-!
# Expected distance to a Gaussian sample convex hull

Source: https://mathoverflow.net/questions/123556

The comparison in the edit asks whether a point drawn from the same law as the
sample has at most the expected distance to the sample convex hull of a point
drawn from the mean-shifted law. The source explicitly proposes the multivariate
normal law and prefers independent draws. The statement gives the comparison
for those draws in every positive dimension and for every positive sample size.

Formalization notes:
* The sample and the unshifted query point are independent with the same
  multivariate normal law, encoded by a finite product measure. The covariance
  is positive definite, so the law is continuous. A common translation of
  all points preserves distances, so the common unshifted mean is set to zero.
* Coordinate zero is the unshifted query. The query plus the given shift has
  the translated law and remains independent of the coordinates forming the hull.
* The sample hull is the set of convex combinations of coordinates one
  through `N`, using the nonnegative, unit-sum weights of `stdSimplex`.
  This set is nonempty and compact for positive `N`, so its distance is a minimum.
* Both distances are required to be integrable, and their Lebesgue integrals
  under the joint law give the two expected distances.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_123556

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sample (d N : ℕ) := Fin (N + 1) → Vec d

noncomputable def joint {d : ℕ} (N : ℕ) (cov : Matrix (Fin d) (Fin d) ℝ) :
    Measure (Sample d N) :=
  Measure.pi fun _ : Fin (N + 1) => multivariateGaussian 0 cov

noncomputable def barycenter {d N : ℕ} (X : Sample d N) : (Fin N → ℝ) →ₗ[ℝ] Vec d :=
  ∑ i : Fin N, (LinearMap.proj (R := ℝ) i).smulRight (X i.succ)

def hull {d N : ℕ} (X : Sample d N) : Set (Vec d) :=
  barycenter X '' stdSimplex ℝ (Fin N)

noncomputable def hullDist {d N : ℕ} (X : Sample d N) (shift : Vec d) : ℝ :=
  Metric.infDist (X 0 + shift) (hull X)

theorem main : ∀ (d N : ℕ), 0 < d → 0 < N →
    ∀ (cov : Matrix (Fin d) (Fin d) ℝ), cov.PosDef → ∀ shift : Vec d,
      Integrable (fun X => hullDist X 0) (joint N cov) ∧
      Integrable (fun X => hullDist X shift) (joint N cov) ∧
      (∫ X, hullDist X 0 ∂(joint N cov)) ≤ (∫ X, hullDist X shift ∂(joint N cov)) := by
  sorry

end OMA.S_mo_123556
