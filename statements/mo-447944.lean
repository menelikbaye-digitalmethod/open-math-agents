import Mathlib

/-! # Detecting non-affine automorphisms of a translation surface
https://mathoverflow.net/questions/447944

Normalizer criterion in a uniformizing presentation of the underlying Riemann
surface. `p` is the covering projection, `U` the biholomorphisms of the cover,
`D` the deck group, and `H` the biholomorphisms downstairs. The hypotheses
express transitivity of deck maps on fibres, lifting of biholomorphisms, and
holomorphicity of descended maps. `T` is the subgroup preserving the given
form (or the affine subgroup). The criterion detects elements outside `T`,
and certifies triviality of the full holomorphic group `H`. When `T` is the
affine group and is already known trivial this rules out both kinds of map.
-/
namespace OMA.S_mo_447944

theorem main : ∀ {Y X : Type*} (p : Y → X) (hp : Function.Surjective p)
    (U D : Subgroup (Equiv.Perm Y)) (H T : Subgroup (Equiv.Perm X)),
    (∀ d, d ∈ D ↔ d ∈ U ∧ ∀ y, p (d y) = p y) →
    (∀ y z, p y = p z → ∃ d ∈ D, d y = z) →
    (∀ f ∈ H, ∃ u ∈ U, ∀ y, p (u y) = f (p y)) →
    (∀ u ∈ U, ∀ f : Equiv.Perm X, (∀ y, p (u y) = f (p y)) → f ∈ H) →
    (∀ u ∈ U, u ∈ Subgroup.normalizer (D : Set (Equiv.Perm Y)) ↔
      ∃ f ∈ H, ∀ y, p (u y) = f (p y)) ∧
    ((∃ f ∈ H, f ∉ T) ↔ ∃ u ∈ U,
      u ∈ Subgroup.normalizer (D : Set (Equiv.Perm Y)) ∧
      ¬ ∃ f ∈ T, ∀ y, p (u y) = f (p y)) ∧
    (H = ⊥ ↔ U ⊓ Subgroup.normalizer (D : Set (Equiv.Perm Y)) = D) := by sorry

end OMA.S_mo_447944
