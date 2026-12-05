import OMAStatements.S_mo_219455
import Mathlib.GroupTheory.OrderOfElement

open CategoryTheory Polynomial
open scoped Polynomial

universe u

private def torsionGenerated (G : GrpCat.{u}) : Subgroup G :=
  Subgroup.closure { g : G | IsOfFinOrder g }

private theorem map_mem_torsionGenerated {G H : GrpCat.{u}} (f : G ⟶ H) :
    torsionGenerated G ≤ (torsionGenerated H).comap f.hom := by
  refine (Subgroup.closure_le _).mpr ?_
  intro g hg
  exact Subgroup.mem_comap.mpr (Subgroup.subset_closure (f.hom.isOfFinOrder hg))

private def torsionGeneratedFunctor : GrpCat.{u} ⥤ GrpCat.{u} where
  obj G := GrpCat.of (torsionGenerated G)
  map f := GrpCat.ofHom <|
    (f.hom.comp (torsionGenerated _).subtype).codRestrict _
      fun x => map_mem_torsionGenerated f x.property
  map_id _ := by
    apply GrpCat.ext
    intro x
    rfl
  map_comp _ _ := by
    apply GrpCat.ext
    intro x
    rfl

private theorem torsionGeneratedFunctor_nonidentity :
    ¬ Nonempty (torsionGeneratedFunctor.{u} ≅ 𝟭 GrpCat.{u}) := by
  rintro ⟨iso⟩
  let G := GrpCat.of (ULift.{u} (Multiplicative ℤ))
  have h : torsionGenerated G ≤ ⊥ := by
    refine (Subgroup.closure_le _).mpr ?_
    intro x hx
    have down := (MulEquiv.ulift : G ≃* Multiplicative ℤ)
    have horder : IsOfFinOrder (down x) := down.toMonoidHom.isOfFinOrder hx
    exact Subgroup.mem_bot.mpr (down.injective (horder.eq_one'.trans down.map_one.symm))
  have : Subsingleton (torsionGeneratedFunctor.obj G) :=
    ⟨fun x y => Subtype.ext
      ((Subgroup.mem_bot.mp (h x.property)).trans
        (Subgroup.mem_bot.mp (h y.property)).symm)⟩
  exact not_subsingleton G (iso.app G).groupIsoToMulEquiv.symm.injective.subsingleton

private noncomputable def finiteGroupEquiv (G : GrpCat.{u}) [Finite G] :
    G ≃* torsionGeneratedFunctor.obj G :=
  (MulEquiv.ofBijective (torsionGenerated G).subtype
    ⟨Subtype.val_injective, fun x =>
      ⟨⟨x, Subgroup.subset_closure (isOfFinOrder_of_finite x)⟩, rfl⟩⟩).symm

private theorem gal_mul_X (f : ℚ[X]) : Nonempty ((f * X).Gal ≃* f.Gal) := by
  by_cases hf : f = 0
  · subst f
    rw [zero_mul]
    exact ⟨MulEquiv.refl _⟩
  refine ⟨MulEquiv.ofBijective (Gal.restrictDvd (dvd_mul_right f X)) ⟨?_, ?_⟩⟩
  · intro a b hab
    exact Gal.restrictProd_injective f X (Prod.ext hab (Subsingleton.elim _ _))
  · exact Gal.restrictDvd_surjective _ (mul_ne_zero hf X_ne_zero)

theorem OMA.solution : type_of% @OMA.S_mo_219455.main := by
  refine ⟨LinearMap.mulRight ℚ X, torsionGeneratedFunctor, torsionGeneratedFunctor_nonidentity, ?_⟩
  intro f
  obtain ⟨e⟩ := gal_mul_X f
  exact ⟨e.trans (MulEquiv.ulift.symm.trans (finiteGroupEquiv (GrpCat.of (ULift f.Gal))))⟩
