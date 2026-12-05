import Mathlib

/-!
The question asks how much of Minkowski's convex body theorem survives for non-convex bodies. This
file states the convex theorem itself: a convex set s symmetric about 0 with μ(s) > 2ᵈ·μ(F), where
F is a fundamental domain of a lattice L in a d-dimensional real space, contains a nonzero point of L.

Source: https://mathoverflow.net/questions/363250
-/

namespace OMA.S_mo_363250

open MeasureTheory

/-- Minkowski's convex body theorem. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] (L : AddSubgroup E) [Countable L]
    (F s : Set E), IsAddFundamentalDomain L F μ → (∀ x ∈ s, -x ∈ s) → Convex ℝ s →
    μ F * 2 ^ Module.finrank ℝ E < μ s → ∃ x ≠ 0, ((x : L) : E) ∈ s := by
  sorry

end OMA.S_mo_363250
