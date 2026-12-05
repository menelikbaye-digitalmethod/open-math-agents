import Mathlib

/-!
# What is the dual of a pre-injective map?

Source: https://mathoverflow.net/questions/120120

For a finite discrete abelian group (G) and an infinite index set (X), a continuous
endomorphism of (G^X) is pre-injective if it is injective on configurations with
finite support. The question asks for the corresponding algebraic property of the
dual endomorphism. The criterion is that the image of the dual endomorphism has
trivial annihilator in the subgroup of finitely supported configurations.

Formalization notes:
* The group is written multiplicatively, so the support consists of coordinates
  different from the identity. Function types carry the product topology.
* Pre-injectivity is `Set.InjOn` on finitely supported configurations. The image
  of a finitely supported configuration is allowed to have infinite support.
* `PontryaginDual.map φ` is the endomorphism of continuous characters obtained by
  precomposing with `φ`. The criterion uses only its image and the evaluation
  pairing with finitely supported configurations, without choosing a
  self-duality of the finite group.
-/

namespace OMA.S_mo_120120

universe u v

/-- The only finitely supported configuration annihilated by all characters in the set is one. -/
def HasTrivialFiniteSupportAnnihilator {X : Type u} {G : Type v}
    [CommGroup G] [TopologicalSpace G] (H : Set (PontryaginDual (X → G))) : Prop :=
  ∀ x : X → G, (Function.mulSupport x).Finite → (∀ χ ∈ H, χ x = 1) → x = 1

theorem main : ∀ (X : Type u) (G : Type v) [Infinite X] [CommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] (φ : (X → G) →ₜ* (X → G)),
    Set.InjOn φ {x | (Function.mulSupport x).Finite} ↔
      HasTrivialFiniteSupportAnnihilator (Set.range (PontryaginDual.map φ)) := by
  sorry

end OMA.S_mo_120120
