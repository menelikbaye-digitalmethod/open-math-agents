import Mathlib

/-!
# Orbits of irreducible representations, the isotropy group H, the double-coset space H\G/H

Source: https://mathoverflow.net/questions/354728
Credit: @xor2k

The question (MathOverflow 354728) sets up: 'If D(K) is an irreducible of K ◁ G, then
D_g(K) ≡ D(g^{-1} K g) are irreducibles of K for all g in G. The elements h generating
representations equivalent to D, constitute an isotropy group: D_h(K) ≃ D(K) <=> h in H < G.'
It then shows that D_{w'}(K) ≃ D_w(K) iff w' = w h with h in H, that this implies
H w' H = H w H, and that the converse holds when H is normal in G, and says: 'While in general
it is not prohibited for one double coset to correspond to several inequivalent irreducibles
(i.e. to several orbits), in the case of H ◁ G the mapping becomes bijective, so one coset
corresponds to one orbit.' The posing sentence is:
  'QUESTION: Can you please offer me a simple example of a situation where w ranges within one
  coset HwH and generates several inequivalent D_w(K) ?'

What is stated: the existence claim behind the request, namely that such a situation exists
already for a finite group: a finite group G, a normal subgroup K, an irreducible complex
representation D of K with isotropy group H, and two elements w, w' of G in the same double
coset (H w' H = H w H) such that D_{w'} and D_w are not equivalent.

Reading choices:
* D_g is the representation k ↦ D(g⁻¹ k g) of K on the same space: `twist`. (`MulAut.conjNormal a`
  is the automorphism k ↦ a k a⁻¹ of K, used with a = g⁻¹.)
* Representations are complex and finite dimensional; irreducible is Mathlib's
  `Representation.IsIrreducible`; equivalence ≃ is the existence of a `Representation.Equiv`
  (a linear isomorphism commuting with the two actions).
* The isotropy group H is the set of h in G with D_h equivalent to D: `isotropy` (a set; it is a
  subgroup, as the post says, but that fact is not needed to state the claim).
* 'w ranges within one coset HwH': w and w' lie in the same (H, H) double coset, written out as
  w' = h₁ * w * h₂ with h₁, h₂ in H.
* 'Several inequivalent D_w(K)': two elements of that double coset with inequivalent D_w, D_{w'}.
* The post does not restrict the kind of group (its tags are group theory and Lie groups). The
  claim is stated with G finite, which is the stronger form of the existence claim and fits the
  request for a simple example; G and the representation space are taken in `Type`.
* The request is for an example, so the choice of which example to give is left to the proof;
  the statement only records that one exists.

Disclosure: the copy of the source page available to us (a dump ending April 2024) contains the
question only, no answers; whether the page has answers, accepted or not, and any later answers
were not available.
-/

namespace OMA.S_mo_354728

/-- The representation `D_g : k ↦ D (g⁻¹ k g)` of the normal subgroup `K`, for `g` in `G`. -/
def twist {G : Type} [Group G] (K : Subgroup G) [K.Normal] {V : Type} [AddCommGroup V]
    [Module ℂ V] (D : Representation ℂ K V) (g : G) : Representation ℂ K V :=
  D.comp (MulAut.conjNormal g⁻¹ : K ≃* K).toMonoidHom

/-- The isotropy group `H` of `D`: the elements `h` of `G` with `D_h` equivalent to `D`. -/
def isotropy {G : Type} [Group G] (K : Subgroup G) [K.Normal] {V : Type} [AddCommGroup V]
    [Module ℂ V] (D : Representation ℂ K V) : Set G :=
  {h | Nonempty ((twist K D h).Equiv D)}

/-- There is a finite group `G`, a normal subgroup `K`, an irreducible complex representation `D`
of `K` and two elements `w`, `w'` of one double coset of the isotropy group of `D` such that
`D_{w'}` and `D_w` are not equivalent. -/
theorem main : ∃ (G : Type) (_ : Group G) (_ : Finite G) (K : Subgroup G) (_ : K.Normal)
    (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (D : Representation ℂ K V), D.IsIrreducible ∧
      ∃ w w' : G, (∃ h₁ ∈ isotropy K D, ∃ h₂ ∈ isotropy K D, w' = h₁ * w * h₂) ∧
        IsEmpty ((twist K D w').Equiv (twist K D w)) := by
  sorry

end OMA.S_mo_354728
