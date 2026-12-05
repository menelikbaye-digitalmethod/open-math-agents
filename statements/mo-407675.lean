import Mathlib

/-!
# Localization of the injective hull of a commutative non-Noetherian ring
Source: https://mathoverflow.net/questions/407675
Credit: @Aryan-Poonacha

The source asks whether the localization E(R)_m of the injective hull E(R) of R
is an injective R_m-module. There are no further asks. The question had no
accepted answer on 2026-11-29. The answer and proof are this submission's own.
An injective hull is an injective module containing R as an essential submodule.
-/
namespace OMA.S_mo_407675

theorem main :
    ∀ (R : Type) [CommRing R], ¬ IsNoetherianRing R →
      ∀ (m : Ideal R) [m.IsMaximal] (E : Type) [AddCommGroup E] [Module R E]
        (i : R →ₗ[R] E), Function.Injective i →
        (∀ N : Submodule R E, N ≠ ⊥ → N ⊓ LinearMap.range i ≠ ⊥) →
        Module.Injective R E →
        Module.Injective (Localization m.primeCompl) (LocalizedModule m.primeCompl E) := by
  sorry

end OMA.S_mo_407675
