import Mathlib

/-!
# Extending event probability limits from a sampled family

Source: https://mathoverflow.net/questions/491470
-/

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_491470

noncomputable def eventProbability (p : ProbabilityMeasure ℝ) (A : Set ℝ) : ℝ :=
  (p.toMeasure A).toReal

/-- It suffices for each law to be in the total variation closure of the affine
hull of the sampled laws. Approximation is expressed through a uniform bound
over Borel events. In particular the convex hull also suffices. -/
theorem main :
    ∀ (γ : ℝ → ProbabilityMeasure ℝ) (s : ℕ → ℝ) (A : ℕ → Set ℝ) (a : ℝ),
      (∀ y, NullSingletonClass (γ y).toMeasure) →
      (∀ m, MeasurableSet (A m)) → 0 < a → a < 1 →
      (∀ i, Tendsto (fun m => eventProbability (γ (s i)) (A m)) atTop (𝓝 a)) →
      (∀ (y ε : ℝ), 0 < ε → ∃ (J : Finset ℕ) (c : ℕ → ℝ),
        (∑ i ∈ J, c i) = 1 ∧
          ∀ E : Set ℝ, MeasurableSet E →
            |eventProbability (γ y) E - ∑ i ∈ J, c i * eventProbability (γ (s i)) E| ≤ ε) →
      ∀ y, Tendsto (fun m => eventProbability (γ y) (A m)) atTop (𝓝 a) := by
  sorry

end OMA.S_mo_491470
