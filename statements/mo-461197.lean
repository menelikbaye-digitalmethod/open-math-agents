import Mathlib
/-! # A question on the maximum principle of second order elliptic equations
https://mathoverflow.net/questions/461197

A counterexample for the Laplacian on the planar unit disk. The epsilon condition is the upper boundary limit condition from inside. The exceptional singleton is null even for arbitrary atomless boundary measures (in particular arc length).
-/
namespace OMA.S_mo_461197
open Filter MeasureTheory InnerProductSpace
open scoped Topology

def Upper (u : ℂ → ℝ) (p : ℂ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝[{z : ℂ | ‖z‖ < 1}] p, u z < ε

theorem main : ∃ u : ℂ → ℝ, (∀ z, ‖z‖ < 1 → HarmonicAt u z) ∧ (∀ p, ‖p‖ = 1 → p ≠ 1 → Upper u p) ∧ (∀ (μ : Measure ℂ) [NullSingletonClass μ], ∀ᵐ p ∂μ, ‖p‖ = 1 → Upper u p) ∧ 0 < u 0 := by sorry
end OMA.S_mo_461197
