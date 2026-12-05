import Mathlib
/-! # Uniform L∞ bound on eigenfunctions of a HS integral operator
https://mathoverflow.net/questions/323797 -/
namespace OMA.S_mo_323797
open MeasureTheory
noncomputable def T {X : Type*} [MeasurableSpace X] (μ : Measure X) (k : X → X → ℝ) (f : X → ℝ) (x : X) := ∫ y, k x y * f y ∂μ

theorem main : ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (k : X → X → ℝ),
  Continuous (Function.uncurry k) → (∀ x y, k x y = k y x) →
  (∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j)) →
  (∀ x y : X, ∃ e : X ≃ₜ X, e x = y ∧ MeasurePreserving e μ μ ∧ ∀ a b, k (e a) (e b) = k a b) →
  (∀ (l : ℝ), l ≠ 0 → ∀ f g : X → ℝ, Continuous f → Continuous g → (∃ x, f x ≠ 0) → (∀ x, T μ k f x = l * f x) → (∀ x, T μ k g x = l * g x) → ∃ c : ℝ, ∀ x, g x = c * f x) →
  ∀ (l : ℝ) (f : X → ℝ), l ≠ 0 → Continuous f → (∀ x, T μ k f x = l * f x) → (∫ x, f x ^ 2 ∂μ) = 1 → ∀ x, |f x| ≤ 1 := by sorry
end OMA.S_mo_323797
