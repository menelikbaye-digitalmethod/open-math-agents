import Mathlib

/-!
# Exponential rate and normalized oscillations of the algebraic norm
Source: https://mathoverflow.net/questions/252312
Credit: @RGerhardt-Pressmind.
-/
namespace OMA.S_mo_252312

open Filter Topology
noncomputable def conjugates (α : ℂ) : Multiset ℂ :=
  ((minpoly ℚ α).map (algebraMap ℚ ℂ)).roots
noncomputable def mahler (α : ℂ) : ℝ :=
  ((conjugates α).map (fun z => max 1 ‖z‖)).prod
noncomputable def normAbs (α : ℂ) (n : ℕ) : ℝ :=
  ((conjugates α).map (fun z => ‖1-z^n‖)).prod
noncomputable def ratio (α : ℂ) (n : ℕ) := normAbs α n / mahler α ^ n
theorem main : ∀ α : ℂ, IsIntegral ℤ α → ‖α‖ = 1 →
  (∀ n : ℕ, 0 < n → α ^ n ≠ 1) →
  1 < mahler α ∧
  Tendsto (fun n : ℕ => Real.log (normAbs α n) / n) atTop (𝓝 (Real.log (mahler α))) ∧
  (∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (fun n => ratio α (f n)) atTop (𝓝 0)) ∧
  ∃ v : ℝ, 0 < v ∧ ∃ f : ℕ → ℕ, StrictMono f ∧
    Tendsto (fun n => ratio α (f n)) atTop (𝓝 v) := by
  sorry

end OMA.S_mo_252312
