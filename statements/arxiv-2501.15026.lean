import Mathlib

/-!
# Mean deflection of an uncompressed Euclidean ball

Mark Ashbaugh, Dorin Bucur, Richard S. Laugesen, and Roméo Leylekian,
*Fourth order Saint-Venant inequalities: maximizing compliance and mean deflection among clamped plates*,
Proposition 2.2, Euclidean case.
https://arxiv.org/abs/2501.15026

In every positive Euclidean dimension, integrating the explicit clamped-ball
deflection in equation (8) gives the mean deflection in Proposition 2.2.
The angular factor is the surface measure of the unit sphere.
-/

namespace OMA.S_arxiv_2501_15026

open MeasureTheory Metric Set

noncomputable def deflection (N : ℕ) (R r : ℝ) : ℝ :=
  (R ^ 2 - r ^ 2) ^ 2 / (8 * N * (N + 2))

theorem main : ∀ (n : ℕ) (R : ℝ), 0 < R →
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      deflection (n + 1) R ‖x‖) =
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ *
      (R ^ (n + 5) / (((n : ℝ) + 1) ^ 2 * (n + 3) ^ 2 * (n + 5))) := by
  sorry

end OMA.S_arxiv_2501_15026
