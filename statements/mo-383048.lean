import Mathlib

/-!
# Existence of a global completion functor

Source: https://mathoverflow.net/questions/383048
Credit: @marcusbuffett

The requested ring does not exist even for the Noetherian base ring ℤ.
For the maximal ideal (p), its local completion is ℤ_[p], and the
denominators are the integers whose images in ZMod p are units.
-/

namespace OMA.S_mo_383048

def denominators (p : ℕ) : Submonoid ℤ :=
  (IsUnit.submonoid (ZMod p)).comap (Int.castRingHom (ZMod p))

def GlobalCompletion (S : Type*) [CommRing S] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    Nonempty (Localization ((denominators p).map (Int.castRingHom S)) ≃+* ℤ_[p])

theorem main : ¬ ∃ (S : Type) (_ : CommRing S) (_ : IsNoetherianRing S),
    GlobalCompletion S := by
  sorry

end OMA.S_mo_383048
