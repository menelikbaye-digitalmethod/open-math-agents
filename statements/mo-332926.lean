import Mathlib

/-!
# Weak continuity of relative entropy at positive masses on isolated points

Source: https://mathoverflow.net/questions/332926
Credit: @marcusbuffett
-/

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

namespace OMA.S_mo_332926

/-- For fixed first argument, a sufficient condition for weak continuity
in the second argument is that the first measure is supported on finitely
many isolated points, and the limiting second measure has positive mass
at each of them. The rest of the space and the other masses are arbitrary. -/
theorem main :
    ∀ {K : Type} [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K] [CompactSpace K]
      [MeasurableSpace K] [BorelSpace K] (μ ν : ProbabilityMeasure K)
      (S : Finset K) (_ : (μ : Measure K) (↑S : Set K)ᶜ = 0)
      (_ : ∀ x ∈ S, IsOpen ({x} : Set K) ∧ 0 < ν {x})
      (νs : ℕ → ProbabilityMeasure K) (_ : Tendsto νs atTop (𝓝 ν)),
        Tendsto (fun n => klDiv (μ : Measure K) (νs n : Measure K))
          atTop (𝓝 (klDiv (μ : Measure K) (ν : Measure K))) := by
  sorry

end OMA.S_mo_332926
