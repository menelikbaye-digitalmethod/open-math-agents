import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Separation.Basic

/-!
# Is there a complex Katětov-Tong theorem?

Source: https://mathoverflow.net/questions/368187 (André Porto, 3 August 2020).
Credit: @Andyi955

For a bounded function `f : X → ℂ` on a topological space `X`, let `limitPoints f x` be the set
of limit points of nets `(f (x_i))` with `x_i → x` (equivalently, cluster points of `f` along
the neighborhood filter of `x`), and let `oscillation f x` be the diameter of the smallest closed
ball in `ℂ` containing `limitPoints f x`.

The question asks whether, for every normal topological space `X` and every bounded function
`f : X → ℂ`, there exists a continuous function `g : X → ℂ` whose supremum distance to `f`
equals half the supremum of `oscillation f x` over `x ∈ X`.
-/

namespace OMA.S_mo_368187

/-- The set of limit points of nets `(f (x_i))` with `x_i → x`, expressed as cluster points of
`f` along the neighborhood filter `nhds x`. -/
def limitPoints {X : Type*} [TopologicalSpace X] (f : X → ℂ) (x : X) : Set ℂ :=
  {z : ℂ | ClusterPt z (Filter.map f (nhds x))}

/-- The oscillation `o_f(x)` of `f : X → ℂ` at `x`, defined as the diameter of the smallest
closed ball containing `limitPoints f x`. -/
noncomputable def oscillation {X : Type*} [TopologicalSpace X] (f : X → ℂ) (x : X) : ℝ :=
  2 * sInf {r : ℝ | 0 ≤ r ∧ ∃ z : ℂ, limitPoints f x ⊆ Metric.closedBall z r}

/-- Complex Katětov-Tong theorem: for every normal space `X` and bounded function `f : X → ℂ`,
there exists a continuous function `g : X → ℂ` such that
`⨆ x, ‖f x - g x‖ = (1 / 2) * ⨆ x, oscillation f x`. -/
theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [NormalSpace X] (f : X → ℂ),
      Bornology.IsBounded (Set.range f) →
        ∃ g : X → ℂ, Continuous g ∧
          (⨆ x : X, ‖f x - g x‖) = (1 / 2 : ℝ) * (⨆ x : X, oscillation f x) := by
  sorry

end OMA.S_mo_368187
