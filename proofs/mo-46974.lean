import OMAStatements.S_mo_46974
import Mathlib

/-!
Proof of mo-46974: a scheme of finite type over a field whose base change to an algebraic
closure is affine is affine.

Route. Let `Y = X ×_S T` with `S`, `T` affine, `T ⟶ S` flat and surjective, `X` quasi-compact and
quasi-separated, `Y` affine.
1. Flat base change of global sections (Mathlib, `isIso_pushoutSection_of_isQuasiSeparated_of_flat_right`)
   says that the square of rings of global sections of `S`, `T`, `X`, `Y` is a pushout.
2. Hence `Spec Γ(Y) ⟶ Spec Γ(X)` is the base change of `T ⟶ S` along `Spec Γ(X) ⟶ S`; in
   particular it is flat, surjective and quasi-compact.
3. By the pasting lemma the square `Y ⟶ Spec Γ(Y)`, `X ⟶ Spec Γ(X)` is a pullback square.
4. `Y ⟶ Spec Γ(Y)` is an isomorphism since `Y` is affine; isomorphisms descend along flat
   surjective quasi-compact morphisms (Mathlib, Stacks 02L4), so `X ⟶ Spec Γ(X)` is an
   isomorphism, that is, `X` is affine.
For the theorem: `X` of finite type over a field is Noetherian, hence quasi-compact and
quasi-separated, and a field extension is faithfully flat.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits MorphismProperty

namespace OMA.P_mo_46974

/-- Affineness descends along a flat surjective base change between affine schemes, for a
quasi-compact quasi-separated scheme. -/
lemma isAffine_of_isPullback {X Y S T : Scheme.{u}} {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S}
    {iY : Y ⟶ T} (H : IsPullback g iY iX f) [IsAffine S] [IsAffine T] [Flat f] [Surjective f]
    [CompactSpace X] [QuasiSeparatedSpace X] [IsAffine Y] : IsAffine X := by
  -- flat base change of global sections
  have hiso : IsIso (pushoutSection H (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤) le_top le_top
      (by simp)) :=
    isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H _ _ _ (isAffineOpen_top S)
      (isAffineOpen_top T) isCompact_univ isQuasiSeparated_univ
  have hpo : IsPushout iX.appTop f.appTop g.appTop iY.appTop := by
    have := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤) le_top le_top
      (by simp)).mp hiso
    simpa [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] using this
  have hspec : IsPullback (Spec.map g.appTop) (Spec.map iY.appTop) (Spec.map iX.appTop)
      (Spec.map f.appTop) := isPullback_SpecMap_of_isPushout _ _ _ _ hpo
  have hbot : IsPullback (Spec.map f.appTop) (inv T.toSpecΓ) (inv S.toSpecΓ) f :=
    IsPullback.of_vert_isIso ⟨by
      rw [IsIso.comp_inv_eq, Category.assoc, Scheme.toSpecΓ_naturality, IsIso.inv_hom_id_assoc]⟩
  -- `Spec Γ(Y) ⟶ Spec Γ(X)` is the base change of `f`
  have hright : IsPullback (Spec.map iY.appTop ≫ inv T.toSpecΓ) (Spec.map g.appTop) f
      (Spec.map iX.appTop ≫ inv S.toSpecΓ) := (hspec.paste_vert hbot).flip
  have hiY : iY = Y.toSpecΓ ≫ Spec.map iY.appTop ≫ inv T.toSpecΓ := by
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hiX : iX = X.toSpecΓ ≫ Spec.map iX.appTop ≫ inv S.toSpecΓ := by
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hbig : IsPullback (Y.toSpecΓ ≫ Spec.map iY.appTop ≫ inv T.toSpecΓ) g f
      (X.toSpecΓ ≫ Spec.map iX.appTop ≫ inv S.toSpecΓ) := by
    rw [← hiY, ← hiX]
    exact H.flip
  -- the square of the canonical morphisms to the spectra of global sections is a pullback
  have hleft : IsPullback Y.toSpecΓ g (Spec.map g.appTop) X.toSpecΓ :=
    hbig.of_right (Scheme.toSpecΓ_naturality g).symm hright
  have hflat : Flat (Spec.map g.appTop) :=
    MorphismProperty.of_isPullback (P := @Flat) hright inferInstance
  have hsurj : Surjective (Spec.map g.appTop) :=
    MorphismProperty.of_isPullback (P := @Surjective) hright inferInstance
  -- descent of isomorphisms
  have hX : IsIso X.toSpecΓ :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := isomorphisms Scheme.{u})
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hleft ⟨⟨hsurj, hflat⟩, inferInstance⟩
      (inferInstanceAs (IsIso Y.toSpecΓ))
  exact ⟨hX⟩

end OMA.P_mo_46974

theorem OMA.solution : type_of% @OMA.S_mo_46974.main := by
  intro k _ K _ _ _ X f _ _ hY
  have hff : (CommRingCat.ofHom (algebraMap k K)).hom.FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  obtain ⟨hfl, hsu⟩ := (flat_and_surjective_SpecMap_iff _).mpr hff
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact OMA.P_mo_46974.isAffine_of_isPullback (IsPullback.of_hasPullback f
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))
