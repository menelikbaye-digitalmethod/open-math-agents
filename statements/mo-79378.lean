import Mathlib

/-!
# Boundary versus interior cells in a convex body

Source: https://mathoverflow.net/questions/79378

For a convex body containing a ball of radius `r`, let `P` count grid
cells meeting the boundary and `I` count grid cells contained in the body.
For cell diameter less than `t * r`, the ratio `P / I` is bounded above by
`((1 + t) / (1 - t))^n - 1`. In particular `P ≤ I` for diameter at most
`r / (8 * n)`. In the Euclidean grid, a side length `k` has diameter at
most `√n * k`, and the inball in the question has `r = 1/n`.
The cells may meet on null boundaries and the inball is centered at the
origin by translation.
-/

namespace OMA.S_mo_79378

open MeasureTheory Set
open scoped Pointwise ENNReal

theorem main :
    ∀ {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
      (K : Set E) (C : ι → Set E) (P I : Finset ι) (r δ v : ℝ),
      IsCompact K → Convex ℝ K → 0 < r → Metric.ball 0 r ⊆ K → 0 < v →
      (∀ i, MeasurableSet (C i)) →
      (∀ i, μ (C i) ≠ ∞ ∧ μ.real (C i) = v) →
      (∀ ⦃i j⦄, i ≠ j → AEDisjoint μ (C i) (C j)) →
      (∀ x ∈ K, ∃ i, x ∈ C i) →
      (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ δ) →
      (∀ i, i ∈ P ↔ (C i ∩ frontier K).Nonempty) →
      (∀ i, i ∈ I ↔ C i ⊆ K) →
      (let n := Module.finrank ℝ E
       (∀ t : ℝ, 0 < t → t < 1 → δ < t * r →
         0 < I.card ∧ (P.card : ℝ) * (1 - t) ^ n ≤
           (I.card : ℝ) * ((1 + t) ^ n - (1 - t) ^ n)) ∧
       (0 < n → δ ≤ r / (8 * (n : ℝ)) → P.card ≤ I.card)) := by
  sorry

end OMA.S_mo_79378
