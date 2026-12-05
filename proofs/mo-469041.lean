import OMAStatements.S_mo_469041

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.Linear CategoryTheory.Pretriangulated CochainComplex.HomComplex

namespace OMA.S_mo_469041

open CochainComplex HomologicalComplex

universe u v

variable {R : Type u} [CommRing R]

private lemma bound (ss : List R) (j : ℤ) (hj : j < -(ss.length : ℤ) ∨ 0 < j) :
    IsZero ((koszul.{u,v} ss).X j) := by
  induction ss generalizing j with
  | nil =>
    exact isZero_single_obj_X _ _ _ _ (by simp at hj; omega)
  | cons s ss ih =>
    change IsZero ((mappingCone (s • 𝟙 (koszul.{u,v} ss))).X j)
    rw [mappingCone.isZero_X_iff]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hj
    exact ⟨ih _ (by omega), ih _ (by omega)⟩

private lemma projective (ss : List R) (j : ℤ) : Projective ((koszul.{u,v} ss).X j) := by
  induction ss generalizing j with
  | nil =>
    by_cases h : j = 0
    · subst j
      exact Projective.of_iso (singleObjXSelf (.up ℤ) 0 (ModuleCat.of R (ULift.{v} R))).symm
        (ModuleCat.projective_of_free ((Module.Basis.singleton Unit R).map ULift.moduleEquiv.symm))
    · exact (isZero_single_obj_X _ _ _ _ h).projective
  | cons s ss ih =>
    let := ih (j + 1)
    let := ih j
    exact Projective.of_iso (homotopyCofiber.XIsoBiprod (s • 𝟙 (koszul.{u,v} ss))
      j (j + 1) rfl).symm inferInstance

private lemma kprojective (ss : List R) : (koszul.{u,v} ss).IsKProjective := by
  let : (koszul.{u,v} ss).IsStrictlyLE 0 :=
    (isStrictlyLE_iff _ 0).2 (fun i hi => bound ss i (Or.inr hi))
  let (i : ℤ) := projective.{u,v} ss i
  exact isKProjective_of_projective _ 0

private lemma ofHom_smul (s : R) {K L : CochainComplex (Mod.{u,v} R) ℤ} (f : K ⟶ L) :
    Cochain.ofHom (s • f) = s • Cochain.ofHom f := by
  apply Cochain.ext₀
  intro i
  rfl

open mappingCone in
/-- The new scalar contracts its cone, and a contraction for a previous scalar
extends to the cone by using opposite signs on the two summands. -/
private lemma cone_scalar_boundary (K : CochainComplex (Mod.{u,v} R) ℤ) (s t : R)
    (ht : t = s ∨ ∃ h : Cochain K K (-1), δ (-1) 0 h = Cochain.ofHom (t • 𝟙 K)) :
    let f := s • 𝟙 K
    ∃ h : Cochain (mappingCone f) (mappingCone f) (-1),
      δ (-1) 0 h = Cochain.ofHom (t • 𝟙 (mappingCone f)) := by
  let f : K ⟶ K := s • 𝟙 K
  change ∃ h : Cochain (mappingCone f) (mappingCone f) (-1),
    δ (-1) 0 h = Cochain.ofHom (t • 𝟙 (mappingCone f))
  have hf : Cochain.ofHom f = s • Cochain.ofHom (𝟙 K) := ofHom_smul s _
  have hid (a : R) : Cochain.ofHom (a • 𝟙 (mappingCone f)) =
      a • ((fst f).1.comp (inl f) (add_neg_cancel 1) +
      (snd f).comp (Cochain.ofHom (inr f)) (add_zero 0)) := by
    rw [mappingCone.id, ofHom_smul]
  rcases ht with rfl | ⟨h, hh⟩
  · refine ⟨descCochain f (m := -2) 0 (inl f) (by decide), ?_⟩
    rw [hid, δ_descCochain _ _ _ _ 0 (by decide)]
    simp only [δ_zero, Int.negOnePow_zero, one_smul, zero_add, δ_inl,
      Cochain.ofHom_comp, hf, Cochain.smul_comp, Cochain.id_comp, Cochain.comp_smul, smul_add]
  · refine ⟨descCochain f (-(h.comp (inl f) (show -1 + -1 = (-2 : ℤ) by decide)))
      (h.comp (Cochain.ofHom (inr f)) (add_zero _)) (by decide), ?_⟩
    rw [hid, δ_descCochain _ _ _ _ 0 (by decide)]
    have hn : (-1 : ℤ).negOnePow = -1 := by decide
    simp only [δ_neg, δ_comp h (inl f) (show -1 + -1 = (-2 : ℤ) by decide) 0 0 (-1)
      (by decide) (by decide) (by decide), δ_comp_ofHom, δ_inl, hh, hn, hf, ofHom_smul,
      Cochain.ofHom_comp, Cochain.smul_comp, Cochain.comp_smul, Cochain.id_comp,
      Int.negOnePow_zero, one_smul, Units.neg_smul, neg_add_rev, neg_neg, smul_add]
    rw [add_assoc, neg_add_cancel, add_zero, Cochain.comp_smul]

private lemma scalar_boundary (ss : List R) (t : R) (ht : t ∈ ss) :
    ∃ h : Cochain (koszul.{u,v} ss) (koszul.{u,v} ss) (-1),
      δ (-1) 0 h = Cochain.ofHom (t • 𝟙 _) := by
  induction ss with
  | nil => simp at ht
  | cons s ss ih =>
    exact cone_scalar_boundary (koszul.{u,v} ss) s t ((List.mem_cons.mp ht).imp id ih)

section

variable [HasDerivedCategory (Mod.{u,v} R)]

private lemma scalar_zero (ss : List R) (t : R) (ht : t ∈ ss) :
    t • 𝟙 (DerivedCategory.Q.obj (koszul.{u,v} ss)) = 0 := by
  obtain ⟨h, hh⟩ := scalar_boundary.{u,v} ss t ht
  have homotopy := (Cochain.equivHomotopy (t • 𝟙 (koszul.{u,v} ss)) 0).symm
    ⟨h, by simp [hh]⟩
  have hz := DerivedCategory.Q_map_eq_of_homotopy (Mod.{u,v} R) homotopy
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] at hz
  exact hz

private lemma qmap_surjective (K L : CochainComplex (Mod.{u,v} R) ℤ) [K.IsKProjective] :
    Function.Surjective (DerivedCategory.Q.map : (K ⟶ L) → _) := by
  let e := DerivedCategory.quotientCompQhIso (Mod.{u,v} R)
  intro g
  obtain ⟨h, hh⟩ := (IsKProjective.Qh_map_bijective K _).2
    (e.hom.app K ≫ g ≫ e.inv.app L)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective h
  refine ⟨f, ?_⟩
  have eq := e.hom.naturality f
  change DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map f) ≫ e.hom.app L =
    e.hom.app K ≫ DerivedCategory.Q.map f at eq
  simp only [hh, Category.assoc, Iso.inv_hom_id_app, comp_id] at eq
  exact (cancel_epi (e.hom.app K)).mp eq.symm

private lemma high_zero (ss : List R) (M : Mod.{u,v} R) (i : ℕ) (hi : ss.length < i)
    (g : DerivedCategory.Q.obj (koszul.{u,v} ss) ⟶
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(i : ℤ)⟧) : g = 0 := by
  let e : ((DerivedCategory.singleFunctor _ 0).obj M)⟦(i : ℤ)⟧ ≅
      DerivedCategory.Q.obj ((singleFunctor _ (-(i : ℤ))).obj M) :=
    ((DerivedCategory.singleFunctors (Mod.{u,v} R)).shiftIso
    (i : ℤ) (-(i : ℤ)) 0 (by omega)).app M
  have := kprojective.{u,v} ss
  obtain ⟨f, hf⟩ := qmap_surjective (koszul.{u,v} ss)
    ((singleFunctor _ (-(i : ℤ))).obj M) (g ≫ e.hom)
  have hzero : f = 0 := by
    apply to_single_hom_ext
    apply (bound ss (-(i : ℤ)) (Or.inl (by omega))).eq_of_src
  apply (cancel_mono e.hom).mp
  simpa only [hzero, Functor.map_zero, zero_comp] using hf.symm

end

/-- Inclusion of the original rank-one summand in degree zero. -/
private noncomputable def start : (ss : List R) →
    ((singleFunctor (Mod.{u,v} R) 0).obj (ModuleCat.of R (ULift.{v} R)) ⟶ koszul.{u,v} ss)
  | [] => 𝟙 _
  | s :: ss => start ss ≫ mappingCone.inr (s • 𝟙 (koszul.{u,v} ss))

private lemma start_aug (I : Ideal R) (ss : List R) (hs : ∀ s ∈ ss, s ∈ I) :
    start.{u,v} ss ≫ augmentation.{u,v} I ss hs =
      (singleFunctor (Mod.{u,v} R) 0).map (quotientMap I) := by
  induction ss with
  | nil => exact Category.id_comp _
  | cons s ss ih =>
    let K := koszul.{u,v} ss
    let φ : K ⟶ K := s • 𝟙 K
    have hc : mappingCone.inr φ ≫ augmentation.{u,v} I (s :: ss) hs =
        augmentation.{u,v} I ss (fun t ht => hs t (List.mem_cons_of_mem _ ht)) :=
      by simp only [augmentation, φ, K, mappingCone.inr_desc]
    calc
      _ = start ss ≫ (mappingCone.inr φ ≫ augmentation I (s :: ss) hs) :=
        Category.assoc _ _ _
      _ = _ := by rw [hc]; exact ih _

private lemma start_injective (ss : List R) (M : Mod.{u,v} R) :
    Function.Injective (fun f : koszul.{u,v} ss ⟶ (singleFunctor _ 0).obj M => start ss ≫ f) := by
  induction ss with
  | nil =>
    intro f g h
    exact (Category.id_comp f).symm.trans (h.trans (Category.id_comp g))
  | cons s ss ih =>
    intro f g hh
    let K := koszul.{u,v} ss
    let φ : K ⟶ K := s • 𝟙 K
    change (start ss ≫ mappingCone.inr φ) ≫ f = (start ss ≫ mappingCone.inr φ) ≫ g at hh
    have hright : mappingCone.inr φ ≫ f = mappingCone.inr φ ≫ g :=
      ih ((Category.assoc _ _ _).symm.trans (hh.trans (Category.assoc _ _ _)))
    apply to_single_hom_ext
    apply mappingCone.ext_from φ 1 0 (by decide)
    · exact (bound ss 1 (Or.inr (by decide))).eq_of_src _ _
    · exact congrArg (fun (l : K ⟶ (singleFunctor _ 0).obj M) => l.f 0) hright

section

variable [HasDerivedCategory (Mod.{u,v} R)]

private lemma aug_surj_zero (ss : List R) (I : Ideal R) (hI : I = Ideal.span {s | s ∈ ss})
    (hs : ∀ s ∈ ss, s ∈ I) (M : Mod.{u,v} R) :
    Function.Surjective (fun f : (DerivedCategory.singleFunctor _ 0).obj (quotientModule I) ⟶
      (DerivedCategory.singleFunctor _ 0).obj M => DerivedCategory.Q.map (augmentation I ss hs) ≫ f) := by
  intro g
  have := kprojective.{u,v} ss
  obtain ⟨f, rfl⟩ := qmap_surjective (koszul.{u,v} ss) ((singleFunctor _ 0).obj M) g
  obtain ⟨k, hk⟩ := (singleFunctor (Mod.{u,v} R) 0).map_surjective (start ss ≫ f)
  have hchain (s : R) (hm : s ∈ ss) : s • f = 0 := by
    obtain ⟨h, hh⟩ := scalar_boundary.{u,v} ss s hm
    have hzero : h.comp (Cochain.ofHom f) (add_zero (-1)) = 0 := by
      apply Cochain.ext
      intro p q hpq
      by_cases hq : q = 0
      · exact (bound ss p (Or.inr (by omega))).eq_of_src _ _
      · exact (isZero_single_obj_X _ _ _ _ hq).eq_of_tgt _ _
    have he := δ_comp_ofHom h f 0
    rw [hzero, δ_zero, hh, ofHom_smul, Cochain.smul_comp, Cochain.id_comp] at he
    apply Cochain.ofHom_injective
    rw [Cochain.ofHom_zero, ofHom_smul, ← he]
  have hkzero (s : R) (hm : s ∈ ss) : s • k = 0 := by
    apply (singleFunctor (Mod.{u,v} R) 0).map_injective
    rw [Functor.map_smul, hk, ← comp_smul, hchain s hm, comp_zero, Functor.map_zero]
  let k₀ : R →ₗ[R] M := k.hom ∘ₗ ULift.moduleEquiv.symm.toLinearMap
  have hker : I ≤ LinearMap.ker k₀ := by
    rw [hI]
    apply Ideal.span_le.mpr
    intro s hm
    change k (ULift.up s) = 0
    have hh := congrArg (fun l : ModuleCat.of R (ULift.{v} R) ⟶ M => l (ULift.up (1 : R)))
      (hkzero s hm)
    have harg : s • (ULift.up (1 : R) : ULift.{v} R) = ULift.up s := by
      change ULift.up (s * 1) = _
      rw [mul_one]
    rw [← harg]
    exact (k.hom.map_smul s (ULift.up 1)).trans hh
  let l : quotientModule.{u,v} I ⟶ M :=
    ModuleCat.ofHom (I.liftQ k₀ hker ∘ₗ ULift.moduleEquiv.toLinearMap)
  have hl : quotientMap I ≫ l = k := by
    ext ⟨x⟩
    rfl
  have hf : augmentation I ss hs ≫ (singleFunctor _ 0).map l = f := by
    apply start_injective ss M
    change start ss ≫ (augmentation I ss hs ≫ (singleFunctor _ 0).map l) = start ss ≫ f
    rw [← assoc, start_aug, ← CategoryTheory.Functor.map_comp, hl, hk]
  refine ⟨(DerivedCategory.singleFunctor _ 0).map l, ?_⟩
  change DerivedCategory.Q.map (augmentation I ss hs) ≫
    DerivedCategory.Q.map ((singleFunctor _ 0).map l) = DerivedCategory.Q.map f
  rw [← CategoryTheory.Functor.map_comp, hf]

/-- Connecting morphisms lift classes one degree at a time along the
successive quotients of the coefficient module by a regular sequence. -/
private lemma regular_surjectivity
    (X Y : DerivedCategory (Mod.{u,v} R)) (a : X ⟶ Y)
    (hzero : ∀ M : Mod.{u,v} R, Function.Surjective
      (fun f : Y ⟶ (DerivedCategory.singleFunctor _ 0).obj M => a ≫ f))
    (ss : List R) (hann : ∀ s ∈ ss, s • 𝟙 X = 0)
    (M : Mod.{u,v} R) (hr : RingTheory.Sequence.IsRegular M ss)
    (i : ℕ) (hi : i ≤ ss.length) :
    Function.Surjective (fun f : Y ⟶ ((DerivedCategory.singleFunctor _ 0).obj M)⟦(i : ℤ)⟧ =>
      a ≫ f) := by
  have at_zero (N : Mod.{u,v} R) : Function.Surjective
      (fun f : Y ⟶ ((DerivedCategory.singleFunctor _ 0).obj N)⟦(0 : ℤ)⟧ => a ≫ f) := by
    let e := (shiftFunctorZero (DerivedCategory (Mod.{u,v} R)) ℤ).app
      ((DerivedCategory.singleFunctor _ 0).obj N)
    intro g
    obtain ⟨f, hf⟩ := hzero N (g ≫ e.hom)
    change a ≫ f = g ≫ e.hom at hf
    refine ⟨f ≫ e.inv, ?_⟩
    change a ≫ f ≫ e.inv = g
    rw [← assoc, hf, assoc, e.hom_inv_id, comp_id]
  induction ss generalizing M i with
  | nil =>
    have : i = 0 := by simpa using hi
    subst i
    exact at_zero M
  | cons s ss ih =>
    cases i with
    | zero => exact at_zero M
    | succ i =>
      obtain ⟨hreg, htail⟩ := (RingTheory.Sequence.isRegular_cons_iff M s ss).mp hr
      let S : ShortComplex (Mod.{u,v} R) := ModuleCat.smulShortComplex M s
      have hS : S.ShortExact := hreg.smulShortComplex_shortExact
      let T : Triangle (DerivedCategory (Mod.{u,v} R)) := hS.singleTriangle
      let F := preadditiveCoyoneda.obj (Opposite.op X)
      have he := F.homologySequence_exact₁ T hS.singleTriangle_distinguished
        (i : ℤ) (↑(i + 1 : ℕ) : ℤ) (by omega)
      rw [ShortComplex.ab_exact_iff_function_exact] at he
      intro g
      let D := ((DerivedCategory.singleFunctor (Mod.{u,v} R) 0).obj M)⟦(↑(i + 1 : ℕ) : ℤ)⟧
      let g₀ : X ⟶ D := g
      have hmap : (show D ⟶ D from T.mor₁⟦(↑(i + 1 : ℕ) : ℤ)⟧') = s • 𝟙 D := by
        change ((DerivedCategory.singleFunctor (Mod.{u,v} R) 0).map (s • 𝟙 M))⟦(↑(i + 1 : ℕ) : ℤ)⟧' = _
        simp only [Functor.map_smul, CategoryTheory.Functor.map_id]
        rfl
      have hkill : s • g₀ = 0 := by
        have h : (s • 𝟙 X) ≫ g₀ = 0 := by rw [hann s List.mem_cons_self, zero_comp]
        simpa only [smul_comp, id_comp] using h
      have hz : g₀ ≫ (s • 𝟙 D) = 0 := by rw [comp_smul, comp_id, hkill]
      have hg : g ≫ T.mor₁⟦(↑(i + 1 : ℕ) : ℤ)⟧' = 0 :=
        (congrArg (fun k : D ⟶ D => g₀ ≫ k) hmap).trans hz
      obtain ⟨g', hg'⟩ := (he g).mp hg
      change X ⟶ T.obj₃⟦(i : ℤ)⟧ at g'
      have hd := preadditiveCoyoneda_homologySequenceδ_apply T (i : ℤ) (↑(i + 1 : ℕ) : ℤ)
        (by omega) (A := Opposite.op X) g'
      obtain ⟨f', hf'⟩ := ih (fun t ht => hann t (List.mem_cons_of_mem _ ht)) S.X₃ htail i
        (by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hi) g'
      let f₀ : Y ⟶ T.obj₃⟦(i : ℤ)⟧ := f'
      have hpre : a ≫ f₀ = g' := hf'
      let d := T.mor₃⟦(i : ℤ)⟧' ≫ (CategoryTheory.shiftFunctorAdd' _ 1 (i : ℤ)
        (↑(i + 1 : ℕ) : ℤ) (by omega)).inv.app _
      refine ⟨f₀ ≫ d, ?_⟩
      exact (Category.assoc a f₀ d).symm.trans
        ((congrArg (fun k : X ⟶ T.obj₃⟦(i : ℤ)⟧ => k ≫ d) hpre).trans (hd.symm.trans hg'))

end

private theorem comparison_surjective (M : Mod.{u,v} R) (I : Ideal R) (ss : List R) (hI : I = Ideal.ofList ss)
    (hs : ∀ s ∈ ss, s ∈ I) (hr : RingTheory.Sequence.IsRegular M ss) (i : ℕ) :
    Function.Surjective (comparison I ss hs M i) := by
  let := HasDerivedCategory.standard (Mod.{u,v} R)
  change Function.Surjective (fun e : Abelian.Ext (quotientModule I) M i =>
    DerivedCategory.Q.map (augmentation I ss hs) ≫ Abelian.Ext.hom e)
  intro g
  by_cases hi : i ≤ ss.length
  · obtain ⟨f, hf⟩ := regular_surjectivity _ _ _ (aug_surj_zero ss I hI hs) ss
      (scalar_zero ss) M hr i hi g
    obtain ⟨e, he⟩ := Abelian.Ext.homEquiv.surjective f
    refine ⟨e, ?_⟩
    change DerivedCategory.Q.map (augmentation I ss hs) ≫ Abelian.Ext.hom e = g
    exact (congrArg (fun k => DerivedCategory.Q.map (augmentation I ss hs) ≫ k) he).trans hf
  · refine ⟨0, ?_⟩
    exact (high_zero ss M i (by omega) _).trans (high_zero ss M i (by omega) g).symm

end OMA.S_mo_469041

open OMA.S_mo_469041 in
theorem OMA.solution : type_of% @OMA.S_mo_469041.main := by
  intro A _ _ _ M I ss hI hr i
  exact comparison_surjective M I ss hI _ hr i
