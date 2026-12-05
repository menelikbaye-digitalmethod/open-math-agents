import Mathlib

/-! How can the maximal ideal space of the Fourier Stieltjes algebra be non-separable?
https://mathoverflow.net/questions/472141 -/
namespace OMA.S_mo_472141
open MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction
noncomputable section
abbrev B := BoundedContinuousFunction ℝ ℂ

def F : Subalgebra ℂ B := Algebra.adjoin ℂ {f | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ x : ℝ, f x = ∫ t, (Real.fourierChar (-(t*x)) : ℂ) ∂μ}

def pointwise (A : Type*) [Ring A] [Algebra ℂ A] : TopologicalSpace (A →ₐ[ℂ] ℂ) := TopologicalSpace.induced (fun χ : A →ₐ[ℂ] ℂ => (χ : A → ℂ)) inferInstance
local instance : TopologicalSpace (B →ₐ[ℂ] ℂ) := pointwise B
local instance : TopologicalSpace (F →ₐ[ℂ] ℂ) := pointwise F

def restrictChar (χ : B →ₐ[ℂ] ℂ) : F →ₐ[ℂ] ℂ := χ.comp F.val

/-- Using the two known spectrum facts in the question, restriction is continuous
but some Fourier-Stieltjes character has no extension to bounded continuous functions. -/
theorem main : (StoneCech ℝ ≃ₜ (B →ₐ[ℂ] ℂ)) → ¬ SeparableSpace (F →ₐ[ℂ] ℂ) → Continuous restrictChar ∧ ∃ φ : F →ₐ[ℂ] ℂ, ∀ χ : B →ₐ[ℂ] ℂ, restrictChar χ ≠ φ := by sorry
end
end OMA.S_mo_472141
