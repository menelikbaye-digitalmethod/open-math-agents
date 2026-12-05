import Mathlib

/-!
# Length of dual module

Source: https://mathoverflow.net/questions/463508
Credit: @Andyi955

Let `R` be a finite commutative principal ideal ring (not necessarily local or a domain), and let
`M` be a finitely generated `R`-module. The dual module is `M^∨ = Hom_R(M, R)` (`M →ₗ[R] R`).
The question conjectures that `M^∨` and `M` have equal length as `R`-modules:
`Module.length R (M →ₗ[R] R) = Module.length R M`.

Conventions:
* `CommRing R`, `Finite R`, and `IsPrincipalIdealRing R` formalize a finite commutative principal
  ideal ring without assuming `R` is local or an integral domain.
* `Module.Finite R M` formalizes that `M` is finitely generated over `R`.
* `Module.length R` is the composition-series length in `ℕ∞`.
-/

namespace OMA.S_mo_463508

theorem main :
    ∀ (R : Type) [CommRing R] [Finite R] [IsPrincipalIdealRing R]
      (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
      Module.length R (M →ₗ[R] R) = Module.length R M := by
  sorry

end OMA.S_mo_463508
