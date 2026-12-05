import Mathlib

/-!
# Krull dimension of non-integral extensions

Source: https://mathoverflow.net/questions/68706
Credit: @marcusbuffett

For a Noetherian base, a singly generated extension has Krull dimension at
most one more than the base. The proposed lower bound can fail even when
the base embeds and the generator is algebraic but nonintegral. Every
discrete valuation ring gives such an example by adjoining the inverse of
a uniformizer, which gives its fraction field.
-/

open Polynomial

namespace OMA.S_mo_68706

theorem main :
    (∀ (R S : Type*) [CommRing R] [IsNoetherianRing R] [CommRing S]
      [Algebra R S] (x : S), Function.Surjective (aeval (R := R) x) →
        ringKrullDim S ≤ ringKrullDim R + 1) ∧
    (∀ (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R],
      ∃ x : FractionRing R, Function.Injective (algebraMap R (FractionRing R)) ∧
        Function.Surjective (aeval (R := R) x) ∧ IsAlgebraic R x ∧ ¬ IsIntegral R x ∧
        ringKrullDim (FractionRing R) = 0 ∧ ringKrullDim R = 1) := by
  sorry

end OMA.S_mo_68706
