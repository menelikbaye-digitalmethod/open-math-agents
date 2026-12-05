import OMAStatements.S_mo_459760

-- Problem: G-modules and modules over the category of simplices of NG (MathOverflow 459760)
-- Upstream: formal-conjectures statements/mo-459760.lean (declaration OMA.S_mo_459760.main)
-- Proof: every pulled-back diagram lastVertex G ⋙ A takes the same value A(star) at all simplices.
-- The diagram M sending a simplex of dimension n to the free ℤ-module on its n + 1 vertices
-- (functorial through the underlying map of finite ordinals) has ranks 1 and 2 at a 0-simplex and a
-- 1-simplex, so it is not of that form.

namespace OMA.P_mo_459760

open CategoryTheory Opposite OMA.S_mo_459760

noncomputable def freeVert : SimplexCategory ⥤ ModuleCat.{0} ℤ where
  obj n := ModuleCat.of ℤ (Fin (n.len + 1) →₀ ℤ)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ f.toOrderHom)
  map_id n := by
    ext1
    rw [SimplexCategory.id_toOrderHom]
    exact Finsupp.lmapDomain_id ℤ ℤ
  map_comp f g := by
    ext1
    rw [SimplexCategory.comp_toOrderHom, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    exact Finsupp.lmapDomain_comp ℤ ℤ (SimplexCategory.Hom.toOrderHom f) (SimplexCategory.Hom.toOrderHom g)

noncomputable def M (G : Type) [Group G] : Simplices G ⥤ ModuleCat.{0} ℤ :=
  (CategoryOfElements.π (nerve (SingleObj G))).leftOp ⋙ freeVert

def X0 (G : Type) [Group G] : Simplices G :=
  op ⟨op (SimplexCategory.mk 0), ComposableArrows.mk₀ (SingleObj.star G)⟩

def X1 (G : Type) [Group G] : Simplices G :=
  op ⟨op (SimplexCategory.mk 1), ComposableArrows.mk₁ (𝟙 (SingleObj.star G))⟩

end OMA.P_mo_459760

open CategoryTheory OMA.P_mo_459760 OMA.S_mo_459760 in
theorem OMA.solution : type_of% @OMA.S_mo_459760.main := by
  intro G _
  refine ⟨M G, fun A ⟨e⟩ => ?_⟩
  let i : (M G).obj (X0 G) ≅ (M G).obj (X1 G) := (e.app (X0 G)).trans (e.app (X1 G)).symm
  have h : Module.finrank ℤ (Fin (0 + 1) →₀ ℤ) = Module.finrank ℤ (Fin (1 + 1) →₀ ℤ) :=
    i.toLinearEquiv.finrank_eq
  simp at h
