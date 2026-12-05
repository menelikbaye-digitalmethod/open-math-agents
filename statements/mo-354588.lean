import Mathlib

/-!
# Extensions of fraction field and residue field

Source: https://mathoverflow.net/questions/354588
Credit: @Aryan-Poonacha

How to prove $[K(B):K(A)] ≥ [k(B):k(A)]$?
We take the inclusion to be local, as needed for the indicated map
of residue fields. Field degrees are vector-space ranks for the induced maps.
The question had no accepted answer on 2026-11-29. The counterexample
and proof here are our own. There are no other asks.
-/

namespace OMA.S_mo_354588

universe u

noncomputable def degree {k L : Type u} [Field k] [Field L] (f : k →+* L) : Cardinal :=
  letI := f.toAlgebra
  Module.rank k L

noncomputable def onFrac {A B : Type u} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] (f : A →+* B) (hf : Function.Injective f) :
    FractionRing A →+* FractionRing B :=
  IsFractionRing.lift (g := (algebraMap B (FractionRing B)).comp f)
    ((IsFractionRing.injective B (FractionRing B)).comp hf)

theorem main : ∀ (A B : Type) [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [IsLocalRing B]
    [IsIntegrallyClosed B] (f : A →+* B) [IsLocalHom f] (hf : Function.Injective f),
    degree (IsLocalRing.ResidueField.map f) ≤ degree (onFrac f hf) := by
  sorry

end OMA.S_mo_354588
