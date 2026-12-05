import Mathlib

namespace OMA.S_mo_412063

/-- The depth of a module `M` over a commutative local ring `R`, defined as the supremum of the
lengths of `M`-regular sequences contained in the maximal ideal of `R`. -/
noncomputable def moduleDepth (R M : Type*) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] : ℕ∞ :=
  ⨆ rs : { rs : List R //
      (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧ RingTheory.Sequence.IsRegular M rs },
    (rs.1.length : ℕ∞)

/-- A module `M` over a commutative local ring `R` is Cohen-Macaulay if it is trivial or its
depth equals the Krull dimension of its support. -/
def IsCohenMacaulayModule (R M : Type*) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] : Prop :=
  Subsingleton M ∨ (moduleDepth R M : WithBot ℕ∞) = Module.supportDim R M

/-- Pushforward of a Cohen-Macaulay module along a finite homomorphism of Noetherian local rings:
if `f : R →+* S` makes `S` a finitely generated `R`-module and `M` is a finitely generated
`S`-module, then `M` has the same depth over `R` and over `S`, and `M` is Cohen-Macaulay over `R`
if and only if `M` is Cohen-Macaulay over `S`. -/
theorem main :
    ∀ {R S M : Type*}
      [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
      (f : R →+* S),
      (letI : Algebra R S := f.toAlgebra; Module.Finite R S) →
      ∀ [AddCommGroup M] [Module S M] [Module.Finite S M],
        letI : Module R M := Module.compHom M f
        (moduleDepth R M = moduleDepth S M) ∧
          (IsCohenMacaulayModule R M ↔ IsCohenMacaulayModule S M) := by
  sorry

end OMA.S_mo_412063
