import Mathlib
/-! # Strong stability of the wave equation with time depending potential
https://mathoverflow.net/questions/332688 -/
namespace OMA.S_mo_332688
noncomputable def energy (v w : ℝ → ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..1, (v t x ^ 2 + w t x ^ 2)
theorem main : ∀ (a y v w : ℝ → ℝ → ℝ), Continuous (Function.uncurry a) →
  (∃ M : ℝ, ∀ t ≥ 0, ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < a t x ∧ a t x ≤ M) →
  Continuous (Function.uncurry y) → Continuous (Function.uncurry v) → Continuous (Function.uncurry w) →
  (∀ t ≥ 0, y t 0 = 0 ∧ y t 1 = 0) →
  (∀ t ≥ 0, ∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun s => y s x) (v t x) t ∧ HasDerivAt (y t) (w t x) x) →
  (∀ t > 0, ∀ x ∈ Set.Ioo (0:ℝ) 1, ∃ z : ℝ, HasDerivAt (w t) z x ∧ HasDerivAt (fun s => v s x) (z - a t x * v t x) t) →
  Filter.Tendsto (energy v w) Filter.atTop (nhds 0) := by sorry
end OMA.S_mo_332688
