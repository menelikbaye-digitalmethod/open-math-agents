import Mathlib

/-! Original question: https://mathoverflow.net/questions/346048 -/
namespace OMA.S_mo_346048

/-- In a DVR, positive-rank-one lattices of finite colength are exactly nonzero ideals. -/
abbrev LatticeOne (R : Type*) [CommRing R] := {I : Ideal R // I ≠ ⊥}

theorem main : ∀ (R S : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S], Nonempty (LatticeOne R ≃o LatticeOne S) := by
  sorry

end OMA.S_mo_346048
