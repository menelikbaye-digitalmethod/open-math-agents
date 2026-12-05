import Mathlib

/-!
# Hilbert transform
[Source](https://mathoverflow.net/questions/262378)
-/

namespace OMA.S_mo_262378

open MeasureTheory
open scoped ENNReal Topology

noncomputable def hilbertTransform (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ =>
    ∫ y in {y : ℝ | ε < |x - y|}, u y / (Complex.I * Real.pi * (x - y))

theorem main :
    ¬ ∃ (p q C : ℝ≥0∞), 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ C < ⊤ ∧
      ∀ (u : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
        eLpNorm (hilbertTransform u) q volume ≤ C * eLpNorm u p volume := by
  sorry

end OMA.S_mo_262378
