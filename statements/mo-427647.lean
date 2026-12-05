import Mathlib

/-!
# Exact sampling for the Gaussian trace importance distribution

Source: https://mathoverflow.net/questions/427647

Diagonalize the positive semidefinite matrix and sample an eigenvector index
with probabilities proportional to its eigenvalue. Along that coordinate use
the square-weighted standard normal, and in all other coordinates draw
independent standard normals. The square-weighted marginal is itself sampled
by one-dimensional rejection from a normal with variance two.
-/

namespace OMA.S_mo_427647

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Mat (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ

noncomputable def biased : Measure ℝ :=
  (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (x ^ 2))

noncomputable def accept (x : ℝ) : ℝ :=
  Real.exp 1 * (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 4))

noncomputable def acceptanceRate : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp 1 / (4 * Real.sqrt 2))

noncomputable def axes (n : ℕ) (i : Fin (n + 1)) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi (fun j => if j = i then biased else gaussianReal 0 1)

noncomputable def rotate {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ (Vec n))
    (z : Fin (n + 1) → ℝ) : Vec n :=
  ∑ j, z j • b j

noncomputable def target {n : ℕ} (A : Mat n) : Measure (Vec n) :=
  (stdGaussian (Vec n)).withDensity
    (fun x => ENNReal.ofReal (inner ℝ x (A.toEuclideanLin x) / A.trace))

theorem main :
    IsProbabilityMeasure biased ∧ (∀ x, 0 ≤ accept x ∧ accept x ≤ 1) ∧
    0 < acceptanceRate ∧
    (gaussianReal 0 2).withDensity (fun x => ENNReal.ofReal (accept x)) =
      acceptanceRate • biased ∧
    ∀ (n : ℕ) (A : Mat n), A.PosSemidef → 0 < A.trace →
      ∃ (b : OrthonormalBasis (Fin (n + 1)) ℝ (Vec n)) (w : Fin (n + 1) → ℝ≥0∞),
        (∑ i, w i) = 1 ∧
        target A = ∑ i, w i • (axes n i).map (rotate b) := by
  sorry

end OMA.S_mo_427647
