import Mathlib

/-!
# An elementary power lower bound for radially increasing analytic functions

Source: https://mathoverflow.net/questions/470988

On a closed Euclidean disk, a real analytic function that vanishes at
the origin and strictly increases outwards on each ray has a uniform
positive power lower bound. One may take any positive integer N that
bounds the first nonzero Taylor degree on every ray.
-/

namespace OMA.S_mo_470988

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main :
    ∀ (δ : ℝ) (f : Plane → ℝ),
      0 < δ → δ < 1 →
      AnalyticOnNhd ℝ f (Metric.closedBall 0 δ) → f 0 = 0 →
      (∀ (v : Plane), ‖v‖ = 1 → StrictMonoOn (fun r : ℝ => f (r • v)) (Set.Icc 0 δ)) →
      (∃ (N : ℕ) (c : ℝ), 0 < N ∧ 0 < c ∧
        ∀ x : Plane, ‖x‖ ≤ δ → c * ‖x‖ ^ N ≤ f x) ∧
      ∀ (p : FormalMultilinearSeries ℝ Plane ℝ) (N : ℕ),
        HasFPowerSeriesAt f p 0 → 0 < N →
        (∀ v : Plane, ‖v‖ = 1 → ∃ n ≤ N, p n (fun _ => v) ≠ 0) →
        ∃ c : ℝ, 0 < c ∧ ∀ x : Plane, ‖x‖ ≤ δ → c * ‖x‖ ^ N ≤ f x := by
  sorry

end OMA.S_mo_470988
