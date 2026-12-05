import Mathlib

/-!
# A simplicial analogue of a Hurewicz fibration

Source: https://mathoverflow.net/questions/396281

The question: call a map `f : X ⟶ Y` of simplicial sets a (simplicial) Hurewicz
fibration when, for every simplicial set `S`, it has the right lifting property with
respect to the inclusion `i : S ⟶ S × Δ[1]` of `S` as the part of `S × Δ[1]` lying over
the 0th vertex of `Δ[1]`.  Question (quoted): if a map of Kan complexes satisfies the right
lifting property with respect to all maps of the form `i : S ⟶ S × Δ[1]` (where `i` is the
inclusion of `S` into, say, the part of `S × Δ[1]` above the 0th vertex of `Δ[1]`), is it
automatically a Kan fibration?

`main` is the affirmative claim: every such map of Kan complexes is a Kan fibration.
This is the main yes/no question of the post (the post has no other precise claim).

Conventions.
* Simplicial sets are Mathlib's `SSet.{0}` (functors `SimplexCategoryᵒᵖ ⥤ Type`).
* Kan complex is Mathlib's `SSet.KanComplex` (the map to the terminal object has the right
  lifting property against all horn inclusions `Λ[n + 1, i] ⟶ Δ[n + 1]`).
* Kan fibration is `HomotopicalAlgebra.Fibration f` for the instance
  `SSet.modelCategoryQuillen`: `f` has the right lifting property against all horn
  inclusions `Λ[n + 1, i] ⟶ Δ[n + 1]`, `n : ℕ`, `i : Fin (n + 2)`.
* `S × Δ[1]` is the cartesian product `S ⊗ Δ[1]` (the monoidal structure on `SSet` is the
  cartesian one) and the inclusion over the 0th vertex is Mathlib's
  `SSet.ι₀ : S ⟶ S ⊗ Δ[1]`, whose first component is the identity and whose second
  component is constant at the vertex `0` of `Δ[1]`.  As in the question, only the 0th
  vertex is used in the hypothesis, and `S` ranges over all simplicial sets.
* Right lifting property is `CategoryTheory.HasLiftingProperty i f`: every commutative
  square from `i` to `f` has a diagonal filler.
-/

namespace OMA.S_mo_396281

open CategoryTheory MonoidalCategory Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen

theorem main : ∀ (X Y : SSet.{0}) (f : X ⟶ Y), SSet.KanComplex X → SSet.KanComplex Y →
    (∀ S : SSet.{0}, HasLiftingProperty (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) f) → Fibration f := by
  sorry

end OMA.S_mo_396281
