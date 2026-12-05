import Mathlib

/-!
# The largest stable ideal contained in a given ideal

Eric Marberg and Brendan Pawlowski, *Ideal transition systems*,
Propositions 3.14–3.15. https://arxiv.org/abs/2412.17320

In the pointwise description of stability for the action on the coordinate
ring, the orbit-closure ideal is the intersection of the preimages of the
ideal by all group elements. It is stable and equals the sum of all stable
ideals contained in the original ideal. This formulation works for any
action by ring automorphisms.
-/

namespace OMA.S_arxiv_2412_17320

def orbitCore {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* (R ≃+* R)) (I : Ideal R) : Ideal R :=
  ⨅ g : G, I.comap (ρ g).toRingHom

def Stable {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* (R ≃+* R)) (I : Ideal R) : Prop :=
  ∀ g : G, ∀ x ∈ I, ρ g x ∈ I

theorem main : ∀ (G R : Type) [Group G] [CommRing R],
    ∀ (ρ : G →* (R ≃+* R)) (I : Ideal R),
      Stable ρ (orbitCore ρ I) ∧
      orbitCore ρ (orbitCore ρ I) = orbitCore ρ I ∧
      orbitCore ρ I = sSup {J : Ideal R | J ≤ I ∧ Stable ρ J} ∧
      (I.IsRadical → (orbitCore ρ I).IsRadical) := by
  sorry

end OMA.S_arxiv_2412_17320
