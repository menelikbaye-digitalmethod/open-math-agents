import Mathlib

/-!
# Hessian of the squared distance to a Jordan curve

Let `γ` be a Jordan curve in `ℝ³`, let `f x = d²(x, γ)`, and let `π x` be the closest point
of `γ` to `x`. Then there is a tubular neighbourhood `U` of `γ` on which the closest point is
unique, `π` is regular, and for all `x ∈ U` and all vectors `v`, `w`:

`H f x (v, w) = -2 ⟪H π x (v, w), x - π x⟫ + 2 ⟪w - Dπ x w, v - Dπ x v⟫`.

Differences from the source:
* The source prints `- 2 (w - Dπ w) · (v - Dπ v)`. The correct sign is `+`. For a straight
  line (a local model, not a Jordan curve), `π` is linear and the Hessian of the squared
  distance is positive semidefinite.
* The question assumes `γ` is `C²`, but the formula uses second derivatives of `π`, and the
  answer takes `π` to be smooth. The closest-point map generally has one derivative fewer
  than the curve, so `γ` is assumed to be `C³` here, which makes `π` `C²`.
* The curve is given by a periodic parametrisation, injective on one period, with nonvanishing
  derivative. The nonvanishing derivative makes the curve an embedded submanifold, as the
  tubular neighbourhood theorem requires.

Source: https://mathoverflow.net/questions/238688

-- Credit: @max-otc
-/

namespace OMA.S_mo_238688

theorem main :
    ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ),
      0 < T →
      ContDiff ℝ 3 γ →
      Function.Periodic γ T →
      Set.InjOn γ (Set.Ico 0 T) →
      (∀ t : ℝ, deriv γ t ≠ 0) →
      ∃ (U : Set (EuclideanSpace ℝ (Fin 3)))
        (π : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        IsOpen U ∧
        Set.range γ ⊆ U ∧
        (∀ x ∈ U,
          π x ∈ Set.range γ ∧
          dist x (π x) = Metric.infDist x (Set.range γ) ∧
          ∀ y ∈ Set.range γ, dist x y = Metric.infDist x (Set.range γ) → y = π x) ∧
        ContDiffOn ℝ 2 π U ∧
        ContDiffOn ℝ 2 (fun y => Metric.infDist y (Set.range γ) ^ 2) U ∧
        ∀ x ∈ U, ∀ v w : EuclideanSpace ℝ (Fin 3),
          fderiv ℝ (fderiv ℝ (fun y => Metric.infDist y (Set.range γ) ^ 2)) x v w =
            -2 * inner ℝ (fderiv ℝ (fderiv ℝ π) x v w) (x - π x)
              + 2 * inner ℝ (w - fderiv ℝ π x w) (v - fderiv ℝ π x v) := by
  sorry

end OMA.S_mo_238688
