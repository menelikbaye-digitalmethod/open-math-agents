import Mathlib

/-!
# Morphism of distinguished triangles where one of the arrows is a quasi-isomorphism

Source: https://mathoverflow.net/questions/366453 (Stabilo, 24 July 2020)
Credit: @sobrien032

> If $f:A\to A'$ is a quasi-isomorphism, then there is a quasi-isomorphism
> $\operatorname{cone}(g)\stackrel{\sim}{\to} \operatorname{cone}(h)$.

`main` states the claimed implication for every such morphism of distinguished triangles.

Conventions:
* `R` is any ring with identity, with no commutativity assumption. The six complexes are
  arbitrary integer-indexed cochain complexes of left `R`-modules. The connecting arrows
  land in the shifts of the first objects by `[1]`.
* Distinguished triangles and their commuting squares are taken in the unbounded derived
  category, as indicated by the derived-categories context. The six objects are the images
  of the specified complexes under the standard localization functor. The horizontal arrows
  are derived-category morphisms. The vertical arrows `f`, `g`, and `h` are cochain maps
  whose images are the components of a morphism of those triangles.
* The cones are Mathlib's cochain mapping cones of the specified cochain maps. The conclusion
  asks for a cochain map in the displayed direction that induces an isomorphism in every
  degree of homology. The degree-zero snake-lemma remark is motivation for the question.
-/

namespace OMA.S_mo_366453

open CategoryTheory CategoryTheory.Pretriangulated

/-- The localization from complexes of left modules to their unbounded derived category. -/
noncomputable abbrev localize.{u, v} (R : Type u) [Ring R] := by
  letI := HasDerivedCategory.standard (ModuleCat.{v} R)
  exact DerivedCategory.Q (C := ModuleCat.{v} R)

universe u v

/-- A quasi-isomorphism in the first component gives a quasi-isomorphism between the
mapping cones of the second and third components. -/
theorem main : ∀ (R : Type u) [Ring R],
    letI := HasDerivedCategory.standard (ModuleCat.{v} R)
    let Q := localize.{u, v} R
    ∀ (A B C A' B' C' : CochainComplex (ModuleCat.{v} R) ℤ)
      (a : Q.obj A ⟶ Q.obj B) (b : Q.obj B ⟶ Q.obj C)
      (c : Q.obj C ⟶ (Q.obj A)⟦(1 : ℤ)⟧)
      (a' : Q.obj A' ⟶ Q.obj B') (b' : Q.obj B' ⟶ Q.obj C')
      (c' : Q.obj C' ⟶ (Q.obj A')⟦(1 : ℤ)⟧)
      (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
      Triangle.mk a b c ∈ distTriang (DerivedCategory (ModuleCat.{v} R)) →
      Triangle.mk a' b' c' ∈ distTriang (DerivedCategory (ModuleCat.{v} R)) →
      Q.map f ≫ a' = a ≫ Q.map g →
      Q.map g ≫ b' = b ≫ Q.map h →
      Q.map h ≫ c' = c ≫ (Q.map f)⟦(1 : ℤ)⟧' →
      QuasiIso f →
      ∃ k : CochainComplex.mappingCone g ⟶ CochainComplex.mappingCone h, QuasiIso k := by
  sorry

end OMA.S_mo_366453
