import Mathlib

/-! # Property of base change map for sheaves
https://mathoverflow.net/questions/504219

We express the claim in its adjunction form. The categories S, X, T, Y
are the module-sheaf categories on S, X, S', X'. The right adjoints
are direct images. The isomorphism c is the commutative-square coherence
for direct images. The four distinguished objects are structure sheaves;
sf, sg, sp, sq are their structure maps. The hypothesis is their
functoriality around the square. The middle factor in the conclusion is
the base-change mate of c. No invertibility of this mate is assumed.
-/
open CategoryTheory
universe v u
namespace OMA.S_mo_504219

theorem main : ∀ {S X T Y : Type u} [Category.{v} S] [Category.{v} X]
    [Category.{v} T] [Category.{v} Y]
    {fL : S ⥤ X} {fR : X ⥤ S} {gL : S ⥤ T} {gR : T ⥤ S}
    {pL : T ⥤ Y} {pR : Y ⥤ T} {qL : X ⥤ Y} {qR : Y ⥤ X}
    (f : fL ⊣ fR) (g : gL ⊣ gR) (p : pL ⊣ pR) (q : qL ⊣ qR)
    (c : pR ⋙ gR ≅ qR ⋙ fR)
    (OS : S) (OX : X) (OT : T) (OY : Y)
    (sf : OS ⟶ fR.obj OX) (sg : OS ⟶ gR.obj OT)
    (sp : OT ⟶ pR.obj OY) (sq : OX ⟶ qR.obj OY),
    sg ≫ gR.map sp ≫ c.hom.app OY = sf ≫ fR.map sq →
    (g.homEquiv OS OT).symm sg ≫ sp =
      gL.map sf ≫ (g.homEquiv (fR.obj OX) (pR.obj (qL.obj OX))).symm
        (fR.map (q.unit.app OX) ≫ c.inv.app (qL.obj OX)) ≫
        pR.map ((q.homEquiv OX OY).symm sq) := by sorry

end OMA.S_mo_504219
