import Mathlib

/-!
Source: https://mathoverflow.net/questions/420463

Can one change coordinates on a centered zonoid so that an additive error for
its normalized support function controls relative error uniformly in the zonoid?
The question writes the support function as the integral of the absolute scalar
product against a probability measure on the Euclidean unit sphere. Positivity
in all nonzero directions encodes that the origin lies in the interior.

Under an invertible matrix A a generating direction z acquires length ‖Az‖.
Its new unit direction is Az/‖Az‖ and its weight is multiplied by ‖Az‖.
Consequently the normalized support is the integral of |x · Az| divided by the
total transformed weight. A positive dimension-only lower bound c means an
additive error less than cε gives relative error less than ε on the whole sphere.

The asker answered this in a MathOverflow update using John's ellipsoid.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_420463

open MeasureTheory Matrix

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sphere (d : ℕ) := Metric.sphere (0 : Euc d) 1
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

noncomputable def support {d : ℕ} (μ : Measure (Sphere d)) (x : Vec d) : ℝ :=
  ∫ z, |x ⬝ᵥ z.val.ofLp| ∂μ

noncomputable def mass {d : ℕ} (μ : Measure (Sphere d)) (A : Mat d) : ℝ :=
  ∫ z, ‖(WithLp.toLp 2 (A *ᵥ z.val.ofLp) : Euc d)‖ ∂μ

noncomputable def normalized {d : ℕ} (μ : Measure (Sphere d)) (A : Mat d) (x : Sphere d) : ℝ :=
  (∫ z, |x.val.ofLp ⬝ᵥ (A *ᵥ z.val.ofLp)| ∂μ) / mass μ A

theorem main : ∀ d : ℕ, 0 < d → ∃ c : ℝ, 0 < c ∧
    ∀ (μ : Measure (Sphere d)) (_ : IsProbabilityMeasure μ),
      (∀ x : Vec d, x ≠ 0 → 0 < support μ x) →
      ∃ A : Mat d, A.det ≠ 0 ∧ 0 < mass μ A ∧ ∀ x : Sphere d, c ≤ normalized μ A x := by
  sorry

end OMA.S_mo_420463
