import Mathlib
/-! # A question on Kähler differentials and cotangent spaces on schemes
https://mathoverflow.net/questions/156686

In a finite-type affine neighbourhood Spec A of the closed point m, the stalk
is A_m. Its scalar action on k is restriction of scalars along the residue
map followed by the structural identification of the residue field with k.
-/
namespace OMA.S_mo_156686
theorem main : ∀ (k A : Type*) [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal],
    let R := Localization.AtPrime m
    ∃ e : IsLocalRing.ResidueField R ≃+* k,
      (e.toRingHom.comp (IsLocalRing.residue R)).comp
        ((algebraMap A R).comp (algebraMap k A)) = RingHom.id k := by sorry
end OMA.S_mo_156686
