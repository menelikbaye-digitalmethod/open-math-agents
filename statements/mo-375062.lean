import Mathlib

/-!
# Convergence of the probability that hitting times being infinity

Source: https://mathoverflow.net/questions/375062
Credit: @marcusbuffett
-/

namespace OMA.S_mo_375062

open scoped BigOperators

open Filter MeasureTheory
open scoped Topology NNReal

def CadlagPath (x : ℝ≥0 → ℝ) : Prop :=
  (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
    ∀ t > 0, ∃ l : ℝ, Tendsto x (𝓝[<] t) (𝓝 l)

def NeverHits {Ω : Type} (X : Ω → ℝ≥0 → ℝ) : Set Ω :=
  {ω | ∀ t, 0 < X ω t}

-- Sufficient conditions as requested. Measure path errors uniformly after
-- division by 1+t. A surviving limiting path has a positive margin in this
-- scale, and a hitting limiting path enters the open negative half-line.
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Xn : ℕ → Ω → ℝ≥0 → ℝ) (X : Ω → ℝ≥0 → ℝ),
      (∀ n ω, CadlagPath (Xn n ω)) → (∀ ω, CadlagPath (X ω)) →
      (∀ n, MeasurableSet (NeverHits (Xn n))) → MeasurableSet (NeverHits X) →
      (∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t, |Xn n ω t - X ω t| ≤ ε * (1 + (t : ℝ))) →
      (∀ᵐ ω ∂μ,
        (∃ c : ℝ, 0 < c ∧ ∀ t : ℝ≥0, c * (1 + (t : ℝ)) ≤ X ω t) ∨
          ∃ t, X ω t < 0) →
      Tendsto (fun n => μ (NeverHits (Xn n))) atTop (𝓝 (μ (NeverHits X))) := by
  sorry

end OMA.S_mo_375062
