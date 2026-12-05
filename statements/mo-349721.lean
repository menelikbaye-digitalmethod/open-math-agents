import Mathlib

/-!
MathOverflow 349721. Surjectivity of an integral operator on L².
https://mathoverflow.net/questions/349721
Credit: @marcusbuffett

One sufficient family allows measurable, variable integration limits with
width bounded below. The first coordinate is e(x), where e is a measurable
change of variables between the intervals which rescales Lebesgue measure
by a constant (for example the affine change between any two intervals).
The conclusion is stated on representatives modulo almost-everywhere equality.
-/
namespace OMA.S_mo_349721
open MeasureTheory Set Filter
open scoped ENNReal

noncomputable def intervalMeasure (a b : ℝ) : Measure ℝ := volume.restrict (Ioo a b)

theorem main : ∀ (a b c d : ℝ), a < b → c < d → ∀ (p q : ℝ → ℝ) (e : ℝ ≃ᵐ ℝ)
    (K : ℝ≥0∞) (δ : ℝ), K ≠ 0 → K ≠ ∞ → 0 < δ → Measurable p → Measurable q →
    MapsTo e (Ioo c d) (Ioo a b) →
    Measure.map e.symm (intervalMeasure a b) = K • intervalMeasure c d →
    (∀ x ∈ Ioo c d, c ≤ q x ∧ q x + δ ≤ p x ∧ p x ≤ d) →
    ∀ g : ℝ → ℝ, MemLp g 2 (intervalMeasure c d) →
      ∃ f : ℝ × ℝ → ℝ, MemLp f 2 ((intervalMeasure a b).prod (intervalMeasure c d)) ∧
        ∀ᵐ x ∂intervalMeasure c d, (∫ s in q x..p x, f (e x,s)) = g x := by sorry
end OMA.S_mo_349721
