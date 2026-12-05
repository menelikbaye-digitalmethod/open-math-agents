import Mathlib
/-! # Quantum states and observables for the non-commutative torus
https://mathoverflow.net/questions/168557

A choice of Hamiltonian in the given representation is the Harper operator. -/
namespace OMA.S_mo_168557
open MeasureTheory
noncomputable section
instance : MeasurableSpace Circle := borel _
instance : BorelSpace Circle := ⟨rfl⟩
abbrev μ : Measure Circle := Measure.haar
abbrev K := Lp ℂ 2 μ
theorem main : ∀ θ : ℝ, Irrational θ → ∃ U V : K ≃ₗᵢ[ℂ] K,
  (∀ f : K, ∀ᵐ z ∂μ, U f z = (z : ℂ) * f z) ∧
  (∀ f : K, ∀ᵐ z ∂μ, V f z = f (Circle.exp (-2 * Real.pi * θ) * z)) ∧
  ∃ H : K →L[ℂ] K, H = U.toContinuousLinearEquiv.toContinuousLinearMap + U.toContinuousLinearEquiv.toContinuousLinearMap.adjoint + V.toContinuousLinearEquiv.toContinuousLinearMap + V.toContinuousLinearEquiv.toContinuousLinearMap.adjoint ∧ H.adjoint = H := by sorry
end
end OMA.S_mo_168557
