import Mathlib
/-! # Time derivative in parabolic Hölder spaces
https://mathoverflow.net/questions/332088

One-dimensional interval case of the proposed universal assertion. We express the weak divergence equation in integral conservation form on interior rectangles: the change of mass equals the integrated outward flux. Spatial Hölder seminorms are uniform in time. -/
namespace OMA.S_mo_332088
open Set MeasureTheory
open scoped Interval

def holder (I : Set ℝ) (β : ℝ) (u : ℝ → ℝ) (K : ℝ) := ∀ x ∈ I, ∀ y ∈ I, |u x - u y| ≤ K * |x-y| ^ β

theorem main : ∀ (T a b α : ℝ), 0 < T → a < b → 0 < α → α < 1 → ∀ f D : ℝ → ℝ → ℝ,
 (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, HasDerivWithinAt (f t) (D t x) (Icc a b) x) →
 (∃ K : ℝ, 0 ≤ K ∧ (∀ x ∈ Icc a b, holder (Icc 0 T) ((1+α)/2) (fun t => f t x) K) ∧ (∀ x ∈ Icc a b, holder (Icc 0 T) (α/2) (fun t => D t x) K) ∧ (∀ t ∈ Icc 0 T, holder (Icc a b) α (D t) K)) →
 ∃ (g : ℝ → ℝ → ℝ) (M : ℝ), 0 ≤ M ∧ (∀ t ∈ Icc 0 T, holder (Icc a b) α (g t) M) ∧
 ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo s T, ∀ x ∈ Ioo a b, ∀ y ∈ Ioo x b,
 (∫ z in x..y, f t z - f s z) = ∫ r in s..t, g r y - g r x := by sorry
end OMA.S_mo_332088
