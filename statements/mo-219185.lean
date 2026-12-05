import Mathlib
/-! # Minimisers and critical points of variational integrals
https://mathoverflow.net/questions/219185

On the open unit square use the affine trial space `x ↦ x₁ + a*x₂ + b`.
Its tangent space consists of all `c*x₂+d`. The two components of the
classical (hence weak) gradient are 1 and a. -/
namespace OMA.S_mo_219185
open MeasureTheory Set
abbrev square := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1
def trial (a b : ℝ) (x : ℝ × ℝ) := x.1 + a*x.2 + b
noncomputable def energy (f : ℝ × ℝ → ℝ) (a _b : ℝ) := ∫ _x : ℝ × ℝ in square, f (1,a)
def nonconst (u : ℝ × ℝ → ℝ) := ∃ x ∈ square, ∃ y ∈ square, u x ≠ u y
theorem main : ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ f ∧
    (∀ p, p.1^2+p.2^2 ≤ f p ∧ f p ≤ 5*(p.1^2+p.2^2)) ∧
    ∃ v u : ℝ, Continuous (trial v 0) ∧ Continuous (trial u 0) ∧
      nonconst (trial v 0) ∧ nonconst (trial u 0) ∧
      (∀ a b, energy f v 0 ≤ energy f a b) ∧ energy f v 0 < energy f u 0 ∧
      ∀ c d : ℝ, HasDerivAt (fun t => energy f (u+t*c) (t*d)) 0 0 := by sorry
end OMA.S_mo_219185
