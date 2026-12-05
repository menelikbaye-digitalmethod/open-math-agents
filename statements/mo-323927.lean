import Mathlib

/-!
# Trace of the adjoint action in the universal enveloping algebra

Source: https://mathoverflow.net/questions/323927
Credit: @Aryan-Poonacha
-/
namespace OMA.S_mo_323927

theorem main : ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L],
    ∃ e : UniversalEnvelopingAlgebra ℂ L, e ≠ 0 ∧ ∀ x : L,
      UniversalEnvelopingAlgebra.ι ℂ x * e - e * UniversalEnvelopingAlgebra.ι ℂ x =
        LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x) • e := by
  sorry

end OMA.S_mo_323927
