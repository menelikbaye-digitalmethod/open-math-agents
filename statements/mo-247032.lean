import Mathlib

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_247032

noncomputable def intervalMean (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ x in a..b, f x

noncomputable def bmo (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ I : {I : ℝ × ℝ // I.1 < I.2},
    ENNReal.ofReal (intervalMean (fun x => |f x - intervalMean f I.1.1 I.1.2|) I.1.1 I.1.2)

/-- Does each bounded continuous multiplier, or even each bounded
Lipschitz multiplier, give a bounded multiplication operator for the BMO
mean-oscillation seminorm? -/
theorem main :
    (∀ f : ℝ → ℝ, Continuous f → BddAbove (Set.range fun x => |f x|) →
      ∃ C : ℝ≥0, ∀ g : ℝ → ℝ, LocallyIntegrable g volume → bmo g ≠ ⊤ →
        bmo (fun x => g x * f x) ≤ (C : ℝ≥0∞) * bmo g) ∨
    (∀ f : ℝ → ℝ, LipschitzWith 1 f → BddAbove (Set.range fun x => |f x|) →
      ∃ C : ℝ≥0, ∀ g : ℝ → ℝ, LocallyIntegrable g volume → bmo g ≠ ⊤ →
        bmo (fun x => g x * f x) ≤ (C : ℝ≥0∞) * bmo g) := by
  sorry

end OMA.S_mo_247032
