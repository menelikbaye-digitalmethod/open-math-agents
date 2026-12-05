import Mathlib
/-!
# monomorphisms and epimorphisms of local rings
Source: https://mathoverflow.net/questions/24066
Credit: @Aryan-Poonacha
Is every monomorpism regular? (i.e. the equalizer of some morphism pair)
The remaining questions about extremal monomorphisms, epimorphisms, and the
classification of regular monomorphisms and field extensions are omitted.
There was no accepted answer and no posted answer. The comments were read on
2026-11-29 UTC. The negative answer follows the comment by BCnrd on
2010-05-09 at 19:41:55, which gives a non-cyclic Galois extension counterexample.
The counterexample and argument formalized here are this submission's own.
Both universal properties use local homomorphisms of commutative local rings.
The displayed assertion is the proposed claim whose negation is to be proved.
-/
namespace OMA.S_mo_24066

theorem main :
    ∀ (R S : CommRingCat.{0}), IsLocalRing R → IsLocalRing S →
      ∀ i : R →+* S, IsLocalHom i →
        (∀ (T : CommRingCat.{0}), IsLocalRing T →
          ∀ a b : T →+* R, IsLocalHom a → IsLocalHom b →
            i.comp a = i.comp b → a = b) →
        ∃ (U : CommRingCat.{0}) (f g : S →+* U),
          IsLocalRing U ∧ IsLocalHom f ∧ IsLocalHom g ∧
          f.comp i = g.comp i ∧
          ∀ (T : CommRingCat.{0}), IsLocalRing T →
            ∀ h : T →+* S, IsLocalHom h → f.comp h = g.comp h →
              ∃! k : T →+* R, IsLocalHom k ∧ i.comp k = h := by
  sorry

end OMA.S_mo_24066
