import Mathlib

/-!
# Equal-volume Voronoi cells on a compact Riemannian manifold

Source: https://mathoverflow.net/questions/437584, the first question.
The manifold is smooth and without boundary, of positive dimension.
Hausdorff measure in that dimension for the Riemannian distance is
proportional to Riemannian volume with a fixed positive factor, which
cancels when comparing the volumes of the open cells.
-/

namespace OMA.S_mo_437584

open Bundle Manifold MeasureTheory
open scoped ContDiff Manifold

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)

def cell {M : Type*} [MetricSpace M] {n : ℕ} (p : Fin n → M) (i : Fin n) : Set M :=
  {x | ∀ j : Fin n, j ≠ i → dist x (p i) < dist x (p j)}

theorem main :
    ∀ (m : ℕ) (M : Type*) [MetricSpace M]
    [ChartedSpace (Space m) M] [IsManifold 𝓘(ℝ, Space m) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) ∞ (Space m)
      (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
    [IsRiemannianManifold 𝓘(ℝ, Space m) M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M],
    0 < m → ∀ n : ℕ, ∃ p : Fin n → M, Function.Injective p ∧
      ∀ i j : Fin n, Measure.hausdorffMeasure (m : ℝ) (cell p i) =
        Measure.hausdorffMeasure (m : ℝ) (cell p j) := by
  sorry

end OMA.S_mo_437584
