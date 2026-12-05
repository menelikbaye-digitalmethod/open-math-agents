import Mathlib

/-!
# MathOverflow 316740

Source: https://mathoverflow.net/questions/316740

Is every smooth group scheme over an Artinian local ring liftable along an
arbitrary small extension of Artinian local rings? The motivating special
case is whether a smooth group scheme over `ℤ/pℤ` always lifts to a smooth
group scheme over `ℤ/p²ℤ`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_316740

/-- A surjective homomorphism of local rings whose kernel `I` satisfies `I * m = 0`. -/
def IsSmallExtension {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) : Prop :=
  Function.Surjective f ∧
  (RingHom.ker f * IsLocalRing.maximalIdeal R = ⊥)

/-- `w'` is a lift of the group scheme `w` along the morphism of bases induced by `φ`. -/
def IsGroupSchemeLift {R S : Type} [CommRing R] [CommRing S]
    {G G' : Scheme} (φ : R →+* S)
    (w : G ⟶ Spec (.of S)) (hG : GrpObj (Over.mk w))
    (w' : G' ⟶ Spec (.of R)) (hG' : GrpObj (Over.mk w')) : Prop :=
  letI := hG
  letI := hG'
  letI : GrpObj (Over.mk (pullback.snd w' (Spec.map (CommRingCat.ofHom φ)))) :=
    Over.grpObjMkPullbackSnd
  Nonempty
    (Grp.mk (Over.mk (pullback.snd w' (Spec.map (CommRingCat.ofHom φ)))) ≅
      Grp.mk (Over.mk w))

theorem main :
    ∀ (R S : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R]
      [CommRing S] [IsLocalRing S] [IsArtinianRing S]
      (φ : R →+* S) [IsLocalHom φ],
      IsSmallExtension φ →
      ∀ (G : Scheme) (w : G ⟶ Spec (.of S)),
        Smooth w →
        ∀ (hG : GrpObj (Over.mk w)),
          ∃ (G' : Scheme) (w' : G' ⟶ Spec (.of R))
            (_ : Smooth w') (hG' : GrpObj (Over.mk w')),
            IsGroupSchemeLift φ w hG w' hG' := by
  sorry

end OMA.S_mo_316740
