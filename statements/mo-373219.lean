import Mathlib

/-! # Ergodicity of a dynamical system on the n-sphere
https://mathoverflow.net/questions/373219 -/
namespace OMA.S_mo_373219
open MeasureTheory Set

/-- The unit three-sphere in complex coordinate pairs. -/
def S := {p : ℂ × ℂ // ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}

instance : TopologicalSpace S := inferInstanceAs (TopologicalSpace (Subtype _))
instance : MeasurableSpace S := borel S
instance : BorelSpace S := ⟨rfl⟩

/-- A periodic sphere flow with a nontrivial invariant measurable set for every
full-support measure (in particular for round surface measure). -/
theorem main : ∃ (v : S → ℂ × ℂ) (F : ℝ → S → S) (T : ℝ),
  Continuous v ∧ (∀ p, v p ≠ 0) ∧
  (∀ p, ((star p.val.1 * (v p).1 + star p.val.2 * (v p).2) : ℂ).re = 0) ∧
  Continuous (Function.uncurry F) ∧ (∀ p, F 0 p = p) ∧
  (∀ s t p, F (s+t) p = F s (F t p)) ∧
  (∀ t p, HasDerivAt (fun u => (F u p).val) (v (F t p)) t) ∧
  0 < T ∧ (∀ t p, F (t+T) p = F t p) ∧
  ∃ A : Set S, MeasurableSet A ∧ (∀ t, F t ⁻¹' A = A) ∧
    ∀ (μ : Measure S) [μ.IsOpenPosMeasure], μ A ≠ 0 ∧ μ Aᶜ ≠ 0 := by sorry
end OMA.S_mo_373219
