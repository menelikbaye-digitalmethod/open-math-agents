import Mathlib

/-!
# Computing the thickness of an ideal at closed points

Tong Zhou, *On the stability of vanishing cycles of étale sheaves in positive
characteristic*, Lemma 3.3(i).
https://arxiv.org/abs/2307.00416

The thickness of an ideal in a Noetherian ring is the least exponent for which
the corresponding power of its radical is contained in the ideal. The global
thickness is the supremum of the thicknesses after localization at all closed
points of the spectrum.
-/

namespace OMA.S_arxiv_2307_00416

noncomputable def thickness {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : ℕ := by
  classical
  exact Nat.find (I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing)

noncomputable def localThickness {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (P : {P : Ideal R // P.IsMaximal}) : ℕ :=
  letI : P.val.IsPrime := P.property.isPrime
  thickness (I.map (algebraMap R (Localization.AtPrime P.val)))

theorem main :
    ∀ {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R),
    thickness I = ⨆ P : {P : Ideal R // P.IsMaximal}, localThickness I P := by
  sorry

end OMA.S_arxiv_2307_00416
