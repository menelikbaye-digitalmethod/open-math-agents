import Mathlib
/-! # Generalizing the heat kernel approach
https://mathoverflow.net/questions/345594
-/
namespace OMA.S_mo_345594
open Filter MeasureTheory Set
open scoped Topology

theorem main : (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (v : E),
    let g := fun t : ℝ => (NormedSpace.exp ((-t) • T)) v
    IntegrableOn g (Ioi 0) → Tendsto g atTop (𝓝 0) → T (∫ t in Ioi 0, g t) = v) ∧
    (∀ (a : ℝ), 0 < a → ∀ v : ℝ, a * (∫ t in Ioi (0 : ℝ), Real.exp (-t * a) * v) = v) := by sorry
end OMA.S_mo_345594
