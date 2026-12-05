import Mathlib

/-! # Projection behavior under the automorphism Phi on a diffuse semi-finite von Neumann algebra
https://mathoverflow.net/questions/483269

Counterexample to the proposed universal vanishing in the diffuse finite algebra
L∞ of the circle with Haar trace. Projections correspond to measurable sets modulo
null sets, products to intersections, and the trace of a projection to its measure.
The automorphism is pullback by a rotation. -/
namespace OMA.S_mo_483269
open MeasureTheory Set Filter
abbrev C := AddCircle (1 : ℝ)
instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem main : ∃ a : C, let T := fun x : C => a + x
    MeasurePreserving T volume volume ∧
    (∀ s : Set C, NullMeasurableSet s volume → volume s ≠ 0 → T ⁻¹' s =ᵐ[volume] s → volume sᶜ = 0) ∧
    (∀ s : Set C, NullMeasurableSet s volume → volume s ≠ 0 → ∃ k : ℕ, 0 < k ∧ volume (s ∩ T^[k] ⁻¹' s) ≠ 0) ∧
    ∃ q : Set C, MeasurableSet q ∧ volume q ≠ 0 ∧ volume ((T ⁻¹' q) \ q) ≠ 0 := by sorry
end OMA.S_mo_483269
