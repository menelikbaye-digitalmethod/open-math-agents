import Mathlib
/-! # Harish-Chandra's submersive principle on closed subsets
https://mathoverflow.net/questions/247669 -/
namespace OMA.S_mo_247669
open MeasureTheory
open scoped ContDiff
/-- Coordinates are grouped by the projection; the distinguished slice is `(x,0,0)`. -/
def Test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f
theorem main : ∀ (a : (ℝ × ℝ) × ℝ → ℝ) (F : ℝ × ℝ → ℝ), Test a → Test F →
    (∀ p : ℝ × ℝ → ℝ, Test p →
      (∫ z, a z * p z.1) = ∫ y, F y * p y) →
    (∀ q : ℝ → ℝ, Test q → (∫ x, a ((x,0),0) * q x) = 0) →
    ∀ x : ℝ, F (x,0) = 0 := by sorry
end OMA.S_mo_247669
