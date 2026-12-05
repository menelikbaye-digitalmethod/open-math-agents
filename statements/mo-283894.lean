import Mathlib
/-! # The minimal injective R-resolution of a D-module
https://mathoverflow.net/questions/283894

One-variable polynomial case, in the Weyl presentation: the extra generator
is a k-linear endomorphism with commutator [d,X]=1. We prove the hull step. -/
namespace OMA.S_mo_283894
open Polynomial
universe u
theorem main : ∀ (k : Type u) [Field k] [CharZero k] (M E : Type u)
    [AddCommGroup M] [Module k M] [Module k[X] M] [IsScalarTower k k[X] M]
    [AddCommGroup E] [Module k E] [Module k[X] E] [IsScalarTower k k[X] E]
    [Module.Injective k[X] E] (i : M →ₗ[k[X]] E), Function.Injective i →
    ∀ d : M →ₗ[k] M, (∀ m, d ((X : k[X]) • m) = (X : k[X]) • d m + m) →
    ∃ D : E →ₗ[k] E, (∀ e, D ((X : k[X]) • e) = (X : k[X]) • D e + e) ∧ ∀ m, D (i m) = i (d m) := by sorry
end OMA.S_mo_283894
