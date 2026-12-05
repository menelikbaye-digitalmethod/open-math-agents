import Mathlib

/-! # Spectral sequences and Koszul complexes in Deformation Theory
https://mathoverflow.net/questions/160865

Question 1, in affine quasi-coherent module language: the ideal sheaf comes by
pushforward from the reduced closed point. Pushforward for this affine map is
restriction of scalars along the residue homomorphism.
-/
namespace OMA.S_mo_160865

theorem main : ∀ (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (a : Ideal R),
    IsLocalRing.maximalIdeal R * a = ⊥ ↔
    ∃ _ : Module (IsLocalRing.ResidueField R) a, ∀ (r : R) (x : a),
      IsLocalRing.residue R r • x = r • x := by sorry

end OMA.S_mo_160865
