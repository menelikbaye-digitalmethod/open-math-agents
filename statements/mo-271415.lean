import Mathlib
/-! # Surjectivity of the divisor pairing
https://mathoverflow.net/questions/271415

Stalkwise criterion: take `R` to be the local ring and `I` the nonzero ideal of the effective Weil divisor. Its dual is the opposite divisorial module (multipliers taking `I` into `R`). Principality at every stalk is precisely the Cartier condition. The algebraic criterion does not need normality or Q-Cartierness.
-/
namespace OMA.S_mo_271415
noncomputable def pairing {R : Type*} [CommRing R] (I : Ideal R) :=
  TensorProduct.lift (LinearMap.id : Module.Dual R I →ₗ[R] (I →ₗ[R] R))
theorem main : ∀ (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R] (I : Ideal R), I ≠ ⊥ →
  (Function.Surjective (pairing I) ↔ ∃ a : R, I = Ideal.span {a}) := by sorry
end OMA.S_mo_271415
