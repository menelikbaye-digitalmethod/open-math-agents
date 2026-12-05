import Mathlib

open TensorProduct

namespace OMA.S_mo_116719

/-- A linear map `f : X → Y` of `R`-modules is *pure* if `f ⊗ N : X ⊗ N → Y ⊗ N` is injective
for every `R`-module `N`. -/
def IsPure (R : Type) [CommRing R] {X Y : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y) : Prop :=
  ∀ (N : Type) [AddCommGroup N] [Module R N], Function.Injective (f.rTensor N)

/-- An `R`-module `M` is *pure-injective* if every linear map `X → M` extends along every pure
monomorphism `X → Y`. -/
def IsPureInjective (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (X Y : Type) [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y),
    Function.Injective f → IsPure R f → ∀ g : X →ₗ[R] M, ∃ h : Y →ₗ[R] M, h ∘ₗ f = g

/-- MathOverflow 116719: is the localization `S⁻¹M` of a pure-injective module `M` over a
commutative noetherian ring `R` (at a multiplicative set `S`) again pure-injective?
Answer: no. There are a commutative noetherian ring `R`, a multiplicative set `S ⊆ R` and a
pure-injective `R`-module `M` such that `S⁻¹M` is not pure-injective. -/
theorem main :
    ¬ ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (S : Submonoid R) (M : Type)
      [AddCommGroup M] [Module R M],
      IsPureInjective R M → IsPureInjective R (LocalizedModule S M) := by
  sorry

end OMA.S_mo_116719
