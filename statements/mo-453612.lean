import Mathlib

/-!
# MathOverflow 453612

Let `𝒜` be an abelian category and `ℬ` a full additive subcategory of `𝒜` consisting of
projective objects. Let `ℬ(𝒜)` be the full subcategory of objects `X` admitting an exact
sequence `B₁ ⟶ B₀ ⟶ X ⟶ 0` with `B₀, B₁ ∈ ℬ`. Auslander (Coherent Functors, Prop. 2.1)
claims that for an additive category `𝒟` with cokernels, the restriction functor
`J : Fun(ℬ(𝒜), 𝒟) ⥤ Fun(ℬ, 𝒟)` induced by the inclusion `ℬ ⊆ ℬ(𝒜)` has a left adjoint.

Translation choices:
* `ℬ` is an `ObjectProperty` of `𝒜` that contains a zero object, is closed under binary
  biproducts (so the full subcategory is additive), and consists of projective objects.
* As in Auslander's paper, `Fun` means additive functors (Mathlib's `⥤+`).
* `ℬ(𝒜)` holds for `X` when there are `f : B₁ ⟶ B₀` and an epimorphism `g : B₀ ⟶ X` with
  `B₀, B₁ ∈ ℬ` such that `B₁ ⟶ B₀ ⟶ X` is exact.
* `J` is precomposition with the inclusion `ℬ ⥤ ℬ(𝒜)`; the claim is `J.IsRightAdjoint`.
-/

namespace OMA.S_mo_453612

open CategoryTheory Limits

universe v u v' u'

/-- The objects of `𝒜` with a presentation `B₁ ⟶ B₀ ⟶ X ⟶ 0` by objects of `ℬ`. -/
def presented {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] (ℬ : ObjectProperty 𝒜) :
    ObjectProperty 𝒜 := fun X =>
  ∃ (B₁ B₀ : 𝒜) (f : B₁ ⟶ B₀) (g : B₀ ⟶ X) (w : f ≫ g = 0),
    ℬ B₁ ∧ ℬ B₀ ∧ Epi g ∧ (ShortComplex.mk f g w).Exact

/-- Every object of `ℬ` lies in `ℬ(𝒜)`, via `0 ⟶ X ⟶ X ⟶ 0` for a zero object `0 ∈ ℬ`. -/
def le_presented {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] (ℬ : ObjectProperty 𝒜)
    [ℬ.ContainsZero] : ℬ ≤ presented ℬ := fun X hX => by
  obtain ⟨Z, hZ, hZ0⟩ := ℬ.exists_prop_of_containsZero
  refine ⟨Z, X, 0, 𝟙 X, by simp, hZ0, hX, inferInstance, ?_⟩
  exact (ShortComplex.exact_iff_mono _ rfl).2 (inferInstanceAs (Mono (𝟙 X)))

/-- The restriction functor `J : Fun(ℬ(𝒜), 𝒟) ⥤ Fun(ℬ, 𝒟)` on additive functors. -/
noncomputable def restriction {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
    (ℬ : ObjectProperty 𝒜) [ℬ.ContainsZero] (𝒟 : Type u') [Category.{v'} 𝒟] [Preadditive 𝒟] :
    ((presented ℬ).FullSubcategory ⥤+ 𝒟) ⥤ (ℬ.FullSubcategory ⥤+ 𝒟) :=
  ObjectProperty.lift _
    (AdditiveFunctor.forget _ _ ⋙ (Functor.whiskeringLeft _ _ 𝒟).obj
      (ObjectProperty.ιOfLE (le_presented ℬ)))
    (fun F => by
      have : (ObjectProperty.ιOfLE (le_presented ℬ)).Additive := ⟨fun {_ _ _ _} => rfl⟩
      change (ObjectProperty.ιOfLE (le_presented ℬ) ⋙ F.obj).Additive
      infer_instance)

theorem main : ∀ {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] (ℬ : ObjectProperty 𝒜)
    [ℬ.ContainsZero], (∀ X Y : 𝒜, ℬ X → ℬ Y → ℬ (X ⊞ Y)) →
    (∀ X : 𝒜, ℬ X → Projective X) →
    ∀ (𝒟 : Type u') [Category.{v'} 𝒟] [Preadditive 𝒟] [HasFiniteBiproducts 𝒟]
    [HasCokernels 𝒟], (restriction ℬ 𝒟).IsRightAdjoint := by
  sorry

end OMA.S_mo_453612
