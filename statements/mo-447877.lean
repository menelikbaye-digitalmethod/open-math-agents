import Mathlib

/-!
# Spherical projection of an isotropic log-concave density

Source: https://mathoverflow.net/questions/447877
Credit: @romechenko

The reference measure is uniform probability on the unit sphere, so
the standard Gaussian has direction density one. Polar integration
gives the projected density. Integrating the dimension-dependent
exponential envelope of Balcan and Long gives an explicit upper bound.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_447877

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def direction {d : ℕ} (x : Point d) : Point d :=
  ‖x‖⁻¹ • x

noncomputable def uniformSphere (d : ℕ) : Measure (Point d) :=
  (stdGaussian (Point d)).map direction

noncomputable def sphereArea (d : ℕ) : ℝ :=
  (d : ℝ) * (volume (Metric.ball (0 : Point d) 1)).toReal

def IsIsotropicLogConcave {d : ℕ} (f : Point d → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x) = 1 ∧
  (∀ i : Fin d, Integrable (fun x => x i * f x) ∧ (∫ x, x i * f x) = 0) ∧
  (∀ i j : Fin d, Integrable (fun x => x i * x j * f x) ∧
    (∫ x, x i * x j * f x) = if i = j then 1 else 0) ∧
  (∀ x y : Point d, ∀ t : ℝ, 0 < t → t < 1 →
    (f x) ^ t * (f y) ^ (1 - t) ≤ f (t • x + (1 - t) • y))

noncomputable def projectedDensity {d : ℕ} (f : Point d → ℝ) (u : Point d) : ℝ :=
  sphereArea d * ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * f (r • u)

noncomputable def densityPrefactor (d : ℕ) : ℝ :=
  (2 : ℝ) ^ (8 * d) * (d : ℝ) ^ ((d : ℝ) / 2) * Real.exp 1

noncomputable def densityDecay (d : ℕ) : ℝ :=
  ((2 : ℝ) ^ (7 * d) *
    (2 * ((d : ℝ) - 1) * (20 * ((d : ℝ) - 1)) ^ (((d : ℝ) - 1) / 2)))⁻¹

noncomputable def angularBound (d : ℕ) : ℝ :=
  if d = 1 then 2 else
    sphereArea d * densityPrefactor d * ((d - 1).factorial : ℝ) / (densityDecay d) ^ d

theorem main :
    ∀ (d : ℕ) (f : Point d → ℝ), 0 < d → IsIsotropicLogConcave f →
      (volume.withDensity (fun x => ENNReal.ofReal (f x))).map direction =
        (uniformSphere d).withDensity (fun u => ENNReal.ofReal (projectedDensity f u)) ∧
      ∀ u : Point d, ‖u‖ = 1 → 0 ≤ projectedDensity f u ∧ projectedDensity f u ≤ angularBound d := by
  sorry

end OMA.S_mo_447877
