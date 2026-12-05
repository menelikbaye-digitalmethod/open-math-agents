import Mathlib

/-! # Flatness from the relation of dimensions of fibers at closed points
https://mathoverflow.net/questions/300337

A sufficient condition: affine regular integral curves, of local dimension one at closed points.
-/
namespace OMA.S_mo_300337

theorem main : ∀ (R S : Type) [CommRing R] [IsDedekindDomain R] [CommRing S]
    [IsDedekindDomain S] [Algebra R S],
    (∀ (p : Ideal R) [p.IsMaximal], ringKrullDim (Localization.AtPrime p) = 1) →
    (∀ (m : Ideal S) [m.IsMaximal], ringKrullDim (Localization.AtPrime m) = 1) →
    (∀ (m : Ideal S) [m.IsMaximal],
      let p := m.comap (algebraMap R S)
      ringKrullDim (Localization.AtPrime m) = ringKrullDim (Localization.AtPrime p) +
        ringKrullDim (Localization.AtPrime m ⧸ (p.map (algebraMap R (Localization.AtPrime m))))) →
    Module.Flat R S := by sorry

end OMA.S_mo_300337
