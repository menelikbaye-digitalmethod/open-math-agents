import Mathlib

namespace OMA.S_mo_319642

universe u

/-- Spectral theory without topology: algebraic spectrum and algebraic adjoint.
Source: https://mathoverflow.net/questions/319642 -/
theorem main : ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
    (A : V →ₗ[ℂ] V),
    (let σ : Set ℂ := {z | ¬ Function.Bijective (⇑(A - z • (LinearMap.id : V →ₗ[ℂ] V)))}
     let σp : Set ℂ := {z | ¬ Function.Injective (⇑(A - z • (LinearMap.id : V →ₗ[ℂ] V)))}
     let σc : Set ℂ := {z | ¬ Function.Surjective (⇑(A - z • (LinearMap.id : V →ₗ[ℂ] V)))}
     σ = σp ∪ σc ∧
     σc = {z | ¬ Function.Injective (⇑(A.dualMap - z • (LinearMap.id : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V)))} ∧
     σc = {z | ∃ ω : Module.Dual ℂ V, ω ≠ 0 ∧ ∀ v : V, ω (A v) = z * ω v}) := by
  sorry

end OMA.S_mo_319642
