import Mathlib
/-!
# A slightly canonical way to associate a scheme to a Noetherian spectral space
Source: https://mathoverflow.net/questions/330178
Credit: @Aryan-Poonacha
The question asks: Does there exist a functor $G:C\rightarrow \mathrm{AffSch}$ such that $F\circ G=I$?
There was no accepted answer on 2026-11-29. The answer and argument here are this
submission's own. The follow-up about possibly nonaffine schemes is left out.
The arrows of C are homeomorphisms. Equality in SpecSpc is tested after its inclusion
as a full subcategory of TopCat, which also reflects equality of objects.
-/
namespace OMA.S_mo_330178

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

structure SpectralObject where
  space : TopCat.{u}
  noetherian : NoetherianSpace space
  spectral : SpectralSpace space

noncomputable instance : Category SpectralObject.{u} where
  Hom X Y := X.space ≅ Y.space
  id X := Iso.refl X.space
  comp f g := f.trans g
  id_comp f := Iso.ext (Category.id_comp f.hom)
  comp_id f := Iso.ext (Category.comp_id f.hom)
  assoc f g h := Iso.ext (Category.assoc f.hom g.hom h.hom)

noncomputable def inclusion : SpectralObject.{u} ⥤ TopCat.{u} where
  obj X := X.space
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

structure AffineObject where
  scheme : Scheme.{u}
  presentation : ∃ R : CommRingCat.{u}, IsNoetherianRing R ∧ Nonempty (scheme ≅ Spec R)

noncomputable instance : Category AffineObject.{u} where
  Hom X Y := X.scheme ⟶ Y.scheme
  id X := 𝟙 X.scheme
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

noncomputable def underlying : AffineObject.{u} ⥤ TopCat.{u} where
  obj X := Scheme.forgetToTop.obj X.scheme
  map f := Scheme.forgetToTop.map f
  map_id X := Scheme.forgetToTop.map_id X.scheme
  map_comp f g := Scheme.forgetToTop.map_comp f g

theorem main : ¬ ∃ G : SpectralObject.{u} ⥤ AffineObject.{u},
    G ⋙ underlying = inclusion := by
  sorry

end OMA.S_mo_330178
