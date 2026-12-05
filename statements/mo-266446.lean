import Mathlib

/-!
# MathOverflow 266446: existence of left Kan extensions

Source: https://mathoverflow.net/questions/266446 (Borceux, Handbook of Categorical
Algebra, vol. 1, exercise 6.7.11).

Claim: given categories `𝒜`, `ℬ`, `𝒞` with `𝒜` small and `𝒞` cocomplete, and functors
`G : 𝒜 ⥤ 𝒞` and `F : 𝒜 ⥤ ℬ`, the left Kan extension of `G` along `F` exists.

Translation choices: as in Borceux, all categories are locally small with respect to one
universe `v` of small sets. So `𝒜 : Type v` is a `SmallCategory`, `ℬ` and `𝒞` have
`v`-small hom-sets (objects in arbitrary universes), and cocompleteness of `𝒞` is
Mathlib's `HasColimits 𝒞`, i.e. all colimits indexed by small categories. The
conclusion is Mathlib's `F.HasLeftKanExtension G`: there is a functor `ℬ ⥤ 𝒞` with a
natural transformation `G ⟶ F ⋙ _` that is initial among such extensions.
The question asks for a route through a specific adjoint functor theorem, but the
mathematical content to be proved is the existence statement.
-/

namespace OMA.S_mo_266446

universe v u₁ u₂

open CategoryTheory

theorem main : ∀ (𝒜 : Type v) [SmallCategory 𝒜] (ℬ : Type u₁) [Category.{v} ℬ]
    (𝒞 : Type u₂) [Category.{v} 𝒞] [Limits.HasColimits 𝒞]
    (G : 𝒜 ⥤ 𝒞) (F : 𝒜 ⥤ ℬ), F.HasLeftKanExtension G := by
  sorry

end OMA.S_mo_266446
