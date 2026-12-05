import OMAStatements.S_mo_347827
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_347827

universe u

private theorem ker_pushout {A B C D : CommRingCat.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {a : B ⟶ D} {b : C ⟶ D}
    (H : IsPushout f g a b) (hg : Function.Surjective g.hom) :
    RingHom.ker a.hom = (RingHom.ker g.hom).map f.hom := by
  let K := (RingHom.ker g.hom).map f.hom
  let q := CommRingCat.ofHom (Ideal.Quotient.mk K)
  have hk : RingHom.ker g.hom ≤ RingHom.ker (f ≫ q).hom := by
    intro x hx
    apply RingHom.mem_ker.mpr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f.hom hx)
  let l := CommRingCat.ofHom (g.hom.liftOfSurjective hg ⟨_, hk⟩)
  have hl : g ≫ l = f ≫ q := by
    apply CommRingCat.hom_ext
    exact g.hom.liftOfSurjective_comp hg ⟨_, hk⟩
  let d := H.desc q l hl.symm
  have hd : a ≫ d = q := H.inl_desc _ _ _
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    rw [← hd, CommRingCat.comp_apply, RingHom.mem_ker.mp hx, d.hom.map_zero]
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    apply RingHom.mem_ker.mpr
    change a (f x) = 0
    rw [← CommRingCat.comp_apply, H.w, CommRingCat.comp_apply, RingHom.mem_ker.mp hx, b.hom.map_zero]

private theorem completion_approximation {R : Type u} [CommRing R] (t : R)
    (n : ℕ) (x : AdicCompletion (Ideal.span {t}) R) :
    ∃ r : R, x - algebraMap R (AdicCompletion (Ideal.span {t}) R) r ∈
      Ideal.span {algebraMap R (AdicCompletion (Ideal.span {t}) R) t ^ n} := by
  let J : Ideal R := Ideal.span {t}
  have hJ : J.FG := Submodule.fg_span_singleton t
  let e := AdicCompletion.eval J R n
  obtain ⟨r, hr⟩ := Submodule.mkQ_surjective _ (e x)
  refine ⟨r, ?_⟩
  have hd : x - algebraMap R (AdicCompletion J R) r ∈ e.ker := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub, AdicCompletion.algebraMap_apply, AdicCompletion.eval_of,
      Algebra.algebraMap_self_apply, hr, sub_self]
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval hJ] at hd
  change x - algebraMap R (AdicCompletion J R) r ∈
    Ideal.span {algebraMap R (AdicCompletion J R) t ^ n}
  change _ ∈ (Ideal.span {t}) ^ n • (⊤ : Submodule R (AdicCompletion J R)) at hd
  simpa only [Ideal.smul_top_eq_map, Ideal.span_singleton_pow, Ideal.map_span,
    Set.image_singleton, map_pow, Submodule.restrictScalars_mem] using hd

private theorem descend_ideal {R : Type u} [CommRing R] (t : R)
    {A B : CommRingCat.{u}}
    {f : CommRingCat.of R ⟶ A}
    {a : A ⟶ B} {b : CommRingCat.of (AdicCompletion (Ideal.span {t}) R) ⟶ B}
    (H : IsPushout f
      (CommRingCat.ofHom (algebraMap R (AdicCompletion (Ideal.span {t}) R))) a b)
    (I : Ideal B) (n : ℕ)
    (hn : (b (algebraMap R (AdicCompletion (Ideal.span {t}) R) t)) ^ n ∈ I) :
    (I.comap a.hom).map a.hom = I := by
  let K := (I.comap a.hom).map a.hom
  let q := Ideal.Quotient.mk K
  let S := (q.comp a.hom).range
  have hpow : (b (algebraMap R (AdicCompletion (Ideal.span {t}) R) t)) ^ n ∈ K := by
    have h : a (f t) = b (algebraMap R (AdicCompletion (Ideal.span {t}) R) t) :=
      congrArg (fun k : CommRingCat.of R ⟶ B => k t) H.w
    rw [← h] at hn ⊢
    change (a.hom (f t)) ^ n ∈ I at hn
    change (a.hom (f t)) ^ n ∈ K
    rw [← map_pow a.hom] at hn ⊢
    exact Ideal.mem_map_of_mem a.hom hn
  have hright (x : AdicCompletion (Ideal.span {t}) R) : q (b x) ∈ S := by
    obtain ⟨r, hr⟩ := completion_approximation t n x
    have h₁ : b.hom (x - algebraMap R (AdicCompletion (Ideal.span {t}) R) r) ∈ K := by
      have h₂ := Ideal.mem_map_of_mem b.hom hr
      rw [Ideal.map_span, Set.image_singleton, map_pow] at h₂
      exact (Ideal.span_singleton_le_iff_mem K).mpr hpow h₂
    refine ⟨f r, ?_⟩
    change q (a (f r)) = q (b x)
    rw [show a (f r) = b (algebraMap R (AdicCompletion (Ideal.span {t}) R) r) from
      congrArg (fun k : CommRingCat.of R ⟶ B => k r) H.w]
    apply (Ideal.Quotient.eq (I := K)).mpr
    simpa only [map_sub, neg_sub] using K.neg_mem h₁
  have hspan : (⊤ : Subring B) ≤ S.comap q := by
    rw [← CommRingCat.closure_range_union_range_eq_top_of_isPushout H, Subring.closure_le]
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨x, rfl⟩
    · exact hright x
  have hKI : K ≤ I := Ideal.map_comap_le
  refine le_antisymm hKI ?_
  intro x hx
  obtain ⟨y, hy⟩ := hspan (show x ∈ (⊤ : Subring B) from trivial)
  have hd : a y - x ∈ K := (Ideal.Quotient.eq (I := K)).mp hy
  have hi : a y ∈ I := by
    rw [← sub_add_cancel (a y) x]
    exact I.add_mem (hKI hd) hx
  have hyK : a y ∈ K := Ideal.mem_map_of_mem a.hom hi
  rw [← sub_sub_cancel (a y) x]
  exact K.sub_mem hyK hd

private theorem ideal_pullback_on_affine {X Y : Scheme.{u}}
    (π : X ⟶ Y) [IsAffineHom π] (J : Y.IdealSheafData) (U : Y.affineOpens) :
    (J.comap π).ideal ⟨π ⁻¹ᵁ U.1, U.2.preimage π⟩ =
      (J.ideal U).map (π.app U.1).hom := by
  let q := J.subschemeι
  let q' := pullback.fst π q
  let π' := pullback.snd π q
  let H : IsPullback q' π' π q := IsPullback.of_hasPullback π q
  have hW : q' ⁻¹ᵁ (π ⁻¹ᵁ U.1) = q' ⁻¹ᵁ (π ⁻¹ᵁ U.1) ⊓ π' ⁻¹ᵁ (q ⁻¹ᵁ U.1) := by
    have h : q' ⁻¹ᵁ (π ⁻¹ᵁ U.1) = π' ⁻¹ᵁ (q ⁻¹ᵁ U.1) := by
      simp only [← Scheme.Hom.comp_preimage, H.w]
    exact (inf_eq_left.mpr h.le).symm
  have HP := (isIso_pushoutSection_iff H le_rfl le_rfl hW).mp
    (isIso_pushoutSection_of_isAffineOpen H le_rfl le_rfl hW
      U.2 (U.2.preimage q) (U.2.preimage π))
  simp only [Scheme.Hom.appLE_eq_app] at HP
  have hk := ker_pushout HP (q.app_surjective U.1 U.2)
  have hJ : J.ideal U = RingHom.ker (q.app U.1).hom := by
    simpa only [Scheme.Hom.ker_apply] using
      congrArg (fun K : Y.IdealSheafData => K.ideal U) J.ker_subschemeι.symm
  rw [Scheme.IdealSheafData.comap, Scheme.Hom.ker_apply, hJ]
  exact hk

private theorem affine_support_power {X : Scheme.{u}} {S : CommRingCat.{u}}
    (p : X ⟶ Spec S) (I : X.IdealSheafData) (V : X.affineOpens) (s : S)
    (hI : (I.support : Set X) ⊆ p ⁻¹' PrimeSpectrum.zeroLocus {s}) :
    ∃ n : ℕ,
      (p.appLE ⊤ V.1 (by simp) ((Scheme.ΓSpecIso S).inv s)) ^ n ∈ I.ideal V := by
  let z := p.appLE ⊤ V.1 (by simp) ((Scheme.ΓSpecIso S).inv s)
  have hzero : X.zeroLocus ({z} : Set Γ(X, V.1)) =
      p ⁻¹' PrimeSpectrum.zeroLocus {s} ∪ (↑V.1 : Set X)ᶜ := by
    have hs : (Spec S).zeroLocus ({(Scheme.ΓSpecIso S).inv s} : Set Γ(Spec S, ⊤)) =
        PrimeSpectrum.zeroLocus {s} := by
      simpa only [Set.image_singleton] using
        Spec_zeroLocus_eq_zeroLocus ({s} : Set S)
    let y := (Scheme.ΓSpecIso S).inv s
    have hle : V.1 ≤ p ⁻¹ᵁ (⊤ : (Spec S).Opens) := by simp
    let m := X.presheaf.map (homOfLE hle).op
    have hz : z = m (p.app ⊤ y) := CommRingCat.comp_apply _ _ _
    calc
      X.zeroLocus ({z} : Set Γ(X, V.1)) =
          X.zeroLocus (m.hom '' ((p.app ⊤).hom '' {y})) := by
        simp only [Set.image_singleton, hz]
      _ = X.zeroLocus ((p.app ⊤).hom '' {y}) ∪ (↑V.1 : Set X)ᶜ :=
        X.zeroLocus_map hle _
      _ = p ⁻¹' PrimeSpectrum.zeroLocus {s} ∪ (↑V.1 : Set X)ᶜ := by
        rw [← Scheme.preimage_zeroLocus, hs]
  have hzero' : PrimeSpectrum.zeroLocus (I.ideal V : Set Γ(X, V.1)) ⊆
      PrimeSpectrum.zeroLocus ({z} : Set Γ(X, V.1)) := by
    intro x hx
    rw [← V.2.fromSpec_preimage_zeroLocus] at hx ⊢
    have hxV : V.2.fromSpec x ∈ V.1 :=
      V.2.range_fromSpec.le ⟨x, rfl⟩
    have hxs : V.2.fromSpec x ∈ I.support :=
      (I.mem_support_iff_of_mem hxV).mpr hx
    change V.2.fromSpec x ∈ X.zeroLocus ({z} : Set Γ(X, V.1))
    rw [hzero]
    exact Or.inl (hI hxs)
  apply ((I.ideal V).mem_radical_iff (r := z)).mp
  rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  exact (PrimeSpectrum.subset_zeroLocus_iff_subset_vanishingIdeal _ _ _).mp hzero' (by simp)

private theorem ideal_descent {R : Type u} [CommRing R] (t : R)
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) :
    let J : Ideal R := Ideal.span {t}
    let Rhat := AdicCompletion J R
    let g := Spec.map (CommRingCat.ofHom (algebraMap R Rhat))
    let X := pullback f g
    let π : X ⟶ Y := pullback.fst f g
    let p : X ⟶ Spec (CommRingCat.of Rhat) := pullback.snd f g
    ∀ I : X.IdealSheafData,
      (I.support : Set X) ⊆ p ⁻¹' PrimeSpectrum.zeroLocus {algebraMap R Rhat t} →
      (I.map π).comap π = I := by
  intro J Rhat g X π p I hI
  let H : IsPullback π p f g := IsPullback.of_hasPullback f g
  have hg : IsAffineHom g := isAffineHom_of_isAffine g
  have : IsAffineHom π := isAffineHom_isStableUnderBaseChange.of_isPullback H.flip hg
  let V (U : Y.affineOpens) : X.affineOpens := ⟨π ⁻¹ᵁ U.1, U.2.preimage π⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top V
    (π.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y))
  intro U
  rw [ideal_pullback_on_affine π (I.map π) U, I.ideal_map_of_isAffineHom π U]
  have hV : (V U).1 = π ⁻¹ᵁ U.1 ⊓ p ⁻¹ᵁ ⊤ := by simp [V]
  have HP := (isIso_pushoutSection_iff H (by simp) (by simp) hV).mp
    (isIso_pushoutSection_of_isAffineOpen H (by simp) (by simp) hV
      (isAffineOpen_top (Spec (CommRingCat.of R)))
      (isAffineOpen_top (Spec (CommRingCat.of Rhat))) U.2)
  let ra := (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U.1 (by simp)
  let rb := (Scheme.ΓSpecIso (CommRingCat.of Rhat)).inv ≫ p.appLE ⊤ (V U).1 (by simp)
  let j := CommRingCat.ofHom (algebraMap R Rhat)
  have HP' : IsPushout ra j (π.app U.1) rb := by
    refine HP.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · simp [ra]
    · have ha : g.appLE ⊤ ⊤ (by simp) = g.appTop := Scheme.Hom.appLE_eq_app g
      rw [ha]
      exact Scheme.ΓSpecIso_naturality j
    · simp [V, Scheme.Hom.appLE_eq_app]
    · simp [rb]
  obtain ⟨n, hn⟩ := affine_support_power p I (V U) (algebraMap R Rhat t) hI
  exact descend_ideal t HP' (I.ideal (V U)) n hn

end OMA.P_mo_347827

theorem OMA.solution : type_of% @OMA.S_mo_347827.main := by
  intro R _ _ _ t _ Y _ f _
  exact OMA.P_mo_347827.ideal_descent t f
