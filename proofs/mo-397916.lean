import OMAStatements.S_mo_397916

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_397916

namespace OMA.S_mo_397916

/-- Global sections take the kernel pair of an effective epimorphism to an equalizer,
with the pullback along that epimorphism as its structure map. -/
private noncomputable def globalSectionsEqualizer {X P D : Scheme} {f : P ⟶ X}
    {p a : D ⟶ P} (pb : IsPullback p a f f) [EffectiveEpi f] :
    IsLimit (Fork.ofι f.appTop (f := p.appTop) (g := a.appTop) (by
      simpa only [Scheme.Hom.comp_appTop] using
        congrArg (fun k : D ⟶ X => k.appTop) pb.w)) := by
  let coequalizerLimit := isColimitCoforkOfEffectiveEpi f pb.cone pb.isLimit
  let oppositeLimit := (Cofork.isColimitOfπEquivIsLimitOp f f pb.w
    (by simpa only [← op_comp] using congrArg Quiver.Hom.op pb.w) rfl) coequalizerLimit
  exact isLimitForkMapOfIsLimit Scheme.Γ _ oppositeLimit

/-- The equalizer property holds on every open of the base. -/
private noncomputable def sectionsEqualizer {X P D : Scheme} {f : P ⟶ X}
    {p a : D ⟶ P} (pb : IsPullback p a f f) [Flat f] [Surjective f] [QuasiCompact f]
    (U : X.Opens)
    (h : f.app U ≫ (pullbackOver f (p ≫ f) p rfl).app (op U) =
      f.app U ≫ (pullbackOver f (p ≫ f) a pb.w).app (op U)) :
    IsLimit (Fork.ofι (f.app U) h) := by
  let V := f ⁻¹ᵁ U
  let W := (p ≫ f) ⁻¹ᵁ U
  have hW : W = p ⁻¹ᵁ V ⊓ a ⁻¹ᵁ V := by
    change p ⁻¹ᵁ V = p ⁻¹ᵁ V ⊓ a ⁻¹ᵁ V
    have e : p ⁻¹ᵁ V = a ⁻¹ᵁ V := congrArg (fun k : D ⟶ X => k ⁻¹ᵁ U) pb.w
    simp only [← e, inf_idem]
  have pbU := Scheme.Hom.isPullback_resLE pb (US := U) (UX := V) (UT := V) le_rfl le_rfl hW
  letI : EffectiveEpi (f.resLE U V le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    have : Surjective (f ∣_ U) := IsZariskiLocalAtTarget.restrict ‹Surjective f› U
    infer_instance
  refine Fork.isLimitOfIsos _ (globalSectionsEqualizer pbU) _ V.topIso W.topIso U.topIso ?_ ?_ ?_
  · change V.topIso.hom ≫ p.appLE V W _ = (p.resLE V W _).appTop ≫ W.topIso.hom
    simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  · change V.topIso.hom ≫ a.appLE V W _ = (a.resLE V W _).appTop ≫ W.topIso.hom
    simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  · change U.topIso.hom ≫ f.app U = (f.resLE U V le_rfl).appTop ≫ V.topIso.hom
    simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    exact congrArg (fun k => U.topIso.hom ≫ k) (Scheme.Hom.app_eq_appLE f)

private theorem invariantPullbackIsIso {X P D : Scheme} (f : P ⟶ X)
    [Flat f] [Surjective f] [QuasiCompact f] (p a : D ⟶ P) (h : p ≫ f = a ≫ f)
    (hi : IsIso (pullback.lift p a h)) : IsIso (invariantPullback f p a h) := by
  have pb : IsPullback p a f f :=
    IsPullback.of_iso_pullback ⟨h⟩ (asIso (pullback.lift p a h))
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  rw [NatTrans.isIso_iff_isIso_app]
  intro U
  let F := pullbackOver f (p ≫ f) p rfl
  let G := pullbackOver f (p ≫ f) a h
  let i := (equalizer.ι F G).app U
  let m : X.presheaf.obj U ⟶ (equalizer F G).obj U := (invariantPullback f p a h).app U
  have hfac : m ≫ i = f.app U.unop := by
    change ((invariantPullback f p a h ≫ equalizer.ι F G).app U) = _
    exact NatTrans.congr_app (equalizer.lift_ι _ _) U
  have hι : i ≫ F.app U = i ≫ G.app U := NatTrans.congr_app (equalizer.condition F G) U
  have hf : f.app U.unop ≫ F.app U = f.app U.unop ≫ G.app U := by
    rw [← hfac, Category.assoc, Category.assoc, hι]
  let sourceLimit := sectionsEqualizer pb U.unop hf
  let targetLimit := isLimitOfHasEqualizerOfPreservesLimit
    ((evaluation _ _).obj U) F G
  let e := sourceLimit.conePointUniqueUpToIso targetLimit
  have he : e.hom = m := by
    apply Fork.IsLimit.hom_ext targetLimit
    exact (IsLimit.conePointUniqueUpToIso_hom_comp sourceLimit targetLimit
      WalkingParallelPair.zero).trans hfac.symm
  change IsIso m
  rw [← he]
  exact e.isIso_hom

end OMA.S_mo_397916

theorem OMA.solution : type_of% @OMA.S_mo_397916.main := by
  intro X P f _ _ _ _ G
  dsimp only
  intro _ _ hi
  exact invariantPullbackIsIso _ _ _ _ hi
