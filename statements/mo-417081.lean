import Mathlib

namespace OMA.S_mo_417081

open Complex MeasureTheory
open scoped Real

noncomputable def kernel (τ z : ℂ) (t : ℝ) : ℂ :=
  exp (2 * π * I * t * z + π * I * (t : ℂ) ^ 2 * τ)

theorem main : ∀ τ : ℂ, 0 < τ.im →
    (∀ z : ℂ, HasSum (fun n : ℤ => kernel τ z n) (jacobiTheta₂ z τ)) ∧
    ¬ ∃ f : ℝ → ℂ, MemLp f 2 volume ∧
      ∀ z : ℂ, (∫ t : ℝ, kernel τ z t * f t) = jacobiTheta₂ z τ := by
  sorry

end OMA.S_mo_417081
