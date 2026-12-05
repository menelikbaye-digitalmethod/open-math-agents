import Mathlib

/-!
# Rational Maps and Boundaries of Convex Hulls

Joseph Malkoun, https://arxiv.org/abs/2004.04538, §3 (Approximation Conjecture).
The extended Hausdorff distance agrees with the usual distance for the compact
sets in the conjecture. The limit as the natural exponent grows is unchanged
by starting it at exponent zero.
-/

namespace OMA.S_arxiv_2004_04538

open Filter Set
open scoped Topology

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def ray {d : ℕ} (x z : Point d) : Point d :=
  ‖z - x‖⁻¹ • (z - x)

noncomputable def weight {n d : ℕ} (x : Fin n → Point d) (y : Point d) (i : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, ‖y - ray (x i) (x j)‖ ^ 2

noncomputable def approximation {n d : ℕ} (x : Fin n → Point d) (m : ℕ)
    (y : Point d) : Point d :=
  (∑ i, weight x y i ^ m)⁻¹ • ∑ i, weight x y i ^ m • x i

/-- Malkoun's Approximation Conjecture for every configuration of distinct points. -/
theorem main :
    ∀ (n d : ℕ), 0 < n → 0 < d →
      ∀ x : Fin n → Point d, Function.Injective x →
        Tendsto (fun m : ℕ =>
          Metric.hausdorffEDist (approximation x m '' Metric.sphere 0 1)
            (frontier (convexHull ℝ (Set.range x)))) atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2004_04538
