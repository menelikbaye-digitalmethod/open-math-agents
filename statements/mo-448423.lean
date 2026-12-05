import Mathlib
/-! # Making a continuous function into embedding by adding additional dimension
https://mathoverflow.net/questions/448423

Concrete example requested in the edit, in dimensions n=3 and k=2.
-/
namespace OMA.S_mo_448423
open scoped ContDiff
abbrev X := ℂ × ℝ
abbrev Y := ℂ × ℂ × ℝ
def antip (p : X) : X := (-p.1, p.2)
def locus (p : X) : Prop := ‖p.1‖ = 1 ∧ p.2 = 0
theorem main : ∃ f : X → Y, ContDiff ℝ ∞ f ∧ (∀ p, Function.Injective (fderiv ℝ f p)) ∧
  (∀ p q, f p = f q ↔ p = q ∨ locus p ∧ q = antip p) ∧
  (∀ g : X → ℝ, Continuous g → ¬ Function.Injective (fun p => (f p, g p))) := by sorry
end OMA.S_mo_448423
