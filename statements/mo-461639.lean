import Mathlib
/-! Existence of solution to Cauchy boundary value problem in Lipschitz class of functions
https://mathoverflow.net/questions/461639 -/
namespace OMA.S_mo_461639
open Set MeasureTheory
abbrev P := ℝ × ℝ
def box := (Ioo (0:ℝ) 1) ×ˢ (Ioo (0:ℝ) 1)
noncomputable def grad (g : P → ℝ) (p : P) : P := (fderiv ℝ g p (1,0), fderiv ℝ g p (0,1))
-- A single traversal of a rectangle, with three linear sides and one reparametrized side.
theorem main : ∀ (h : ℝ) (g : P → ℝ) (a : ℝ → ℝ), 0 < h → ContDiff ℝ 1 g → Continuous a → StrictMono a → a 0 = 0 → a 1 = 1 →
 (∀ t ∈ Icc (0:ℝ) 1, grad g (t,0) = (t,0) ∧ grad g (1,t) = (1,h*t) ∧ grad g (t,1) = (a t,h) ∧ grad g (0,t) = (0,h*t)) →
 ∃ u : P → ℝ, (∃ K : NNReal, LipschitzOnWith K u (closure box)) ∧ Continuous u ∧ EqOn u g boxᶜ ∧ ∀ᵐ p : P, p ∈ box → DifferentiableAt ℝ u p ∧ grad u p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) h := by sorry
end OMA.S_mo_461639
