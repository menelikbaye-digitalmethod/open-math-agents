import OMAStatements.S_mo_472677

noncomputable section

open CategoryTheory CategoryTheory.Limits

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace Cex

open HomologicalComplex ShortComplex

abbrev Rep := Fin 2 ⥤ FGModuleCat.{0} (ZMod 2)

abbrev upZ : ComplexShape ℤ := ComplexShape.up ℤ

abbrev line : FGModuleCat.{0} (ZMod 2) := FGModuleCat.of (ZMod 2) (ZMod 2)

/-- The constant one-dimensional representation of the chain `0 < 1`. -/
abbrev constLine : Rep where
  obj _ := line
  map _ := 𝟙 line
  map_id _ := rfl
  map_comp _ _ := by simp

lemma fin2_le_one (i : Fin 2) : i ≤ 1 := by
  rw [Fin.le_iff_val_le_val]
  have hi := i.isLt
  omega

-- A one-dimensional space over a field is injective in `FGModuleCat`.
lemma injective_line : Injective line := by
  refine ⟨fun {X Y} g f [Mono f] => ?_⟩
  have hinj : Function.Injective f.hom.hom := by
    intro x y hxy
    let sx : line ⟶ X :=
      ObjectProperty.homMk
        (ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (X : Type) x))
    let sy : line ⟶ X :=
      ObjectProperty.homMk
        (ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (X : Type) y))
    have hsx_eq : sx.hom.hom = LinearMap.toSpanSingleton (ZMod 2) (X : Type) x := by
      simp [sx, ObjectProperty.homMk_hom]
    have hsy_eq : sy.hom.hom = LinearMap.toSpanSingleton (ZMod 2) (X : Type) y := by
      simp [sy, ObjectProperty.homMk_hom]
    have hsx (r : ZMod 2) : sx.hom.hom r = r • x := by
      rw [hsx_eq, LinearMap.toSpanSingleton, LinearMap.smulRight_apply, LinearMap.id_apply]
    have hsy (r : ZMod 2) : sy.hom.hom r = r • y := by
      rw [hsy_eq, LinearMap.toSpanSingleton, LinearMap.smulRight_apply, LinearMap.id_apply]
    have hs : sx ≫ f = sy ≫ f := by
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      rw [FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
        LinearMap.comp_apply, hsx, hsy, LinearMap.map_smul, LinearMap.map_smul, hxy]
    have hs' : sx = sy := (cancel_mono f).mp hs
    have h1 : sx.hom.hom (1 : ZMod 2) = sy.hom.hom 1 :=
      congrArg (fun e : line ⟶ X => e.hom.hom (1 : ZMod 2)) hs'
    rw [hsx, hsy, one_smul, one_smul] at h1
    exact h1
  obtain ⟨ℓ, hℓ⟩ :=
    (Module.injective_of_isSemisimpleRing (ZMod 2) (ZMod 2)).out f.hom.hom hinj g.hom.hom
  let hℓm : Y ⟶ line := ObjectProperty.homMk (ModuleCat.ofHom ℓ)
  have hℓeq : hℓm.hom.hom = ℓ := by
    simp [hℓm, ObjectProperty.homMk_hom]
  refine ⟨hℓm, ?_⟩
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [FGModuleCat.hom_hom_comp, LinearMap.comp_apply, hℓeq]
  exact hℓ x

-- Extend a map into `constLine` along a monomorphism by linear algebra at the top vertex.
lemma injective_constLine : Injective constLine where
  factors {A B} g f [Mono f] := by
    have hmono : Mono (f.app (1 : Fin 2)) :=
      ((NatTrans.mono_iff_mono_app f).mp (by assumption)) (1 : Fin 2)
    let h1 : B.obj (1 : Fin 2) ⟶ line :=
      @Injective.factorThru (FGModuleCat.{0} (ZMod 2)) _ line (A.obj (1 : Fin 2))
        (B.obj (1 : Fin 2)) injective_line (g.app (1 : Fin 2)) (f.app (1 : Fin 2)) hmono
    have h1_spec : f.app (1 : Fin 2) ≫ h1 = g.app (1 : Fin 2) :=
      @Injective.comp_factorThru (FGModuleCat.{0} (ZMod 2)) _ line (A.obj (1 : Fin 2))
        (B.obj (1 : Fin 2)) injective_line (g.app (1 : Fin 2)) (f.app (1 : Fin 2)) hmono
    let η : B ⟶ constLine := {
      app := fun i => B.map (homOfLE (fin2_le_one i)) ≫ h1
      naturality := by
        intro i j φ
        have hle : φ ≫ homOfLE (fin2_le_one j) = homOfLE (fin2_le_one i) :=
          Subsingleton.elim _ _
        rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp, hle] }
    refine ⟨η, ?_⟩
    apply NatTrans.ext
    funext i
    change f.app i ≫ (B.map (homOfLE (fin2_le_one i)) ≫ h1) = g.app i
    rw [← Category.assoc, ← f.naturality (homOfLE (fin2_le_one i)), Category.assoc, h1_spec,
      g.naturality (homOfLE (fin2_le_one i)), Category.comp_id]

lemma rel01 : upZ.Rel 0 1 := rfl

abbrev Icomplex : CochainComplex Rep ℤ := (single Rep upZ (1 : ℤ)).obj constLine

abbrev Kcomplex : CochainComplex Rep ℤ := (single Rep upZ (0 : ℤ)).obj constLine

abbrev Jcomplex : CochainComplex Rep ℤ := double (𝟙 constLine) rel01

abbrev jIso0 : Jcomplex.X 0 ≅ constLine := doubleXIso₀ (𝟙 constLine) rel01

abbrev jIso1 : Jcomplex.X 1 ≅ constLine := doubleXIso₁ (𝟙 constLine) rel01 zero_ne_one

abbrev iIso : Icomplex.X 1 ≅ constLine := singleObjXSelf upZ 1 constLine

abbrev kIso : Kcomplex.X 0 ≅ constLine := singleObjXSelf upZ 0 constLine

def incl : Icomplex ⟶ Jcomplex :=
  mkHomFromSingle jIso1.inv (fun k _ => by
    simp [Jcomplex, double_d_eq_zero₀ (𝟙 constLine) rel01 1 k one_ne_zero])

def proj : Jcomplex ⟶ Kcomplex :=
  mkHomToSingle jIso0.hom (fun i _ => by
    simp [Jcomplex, double_d_eq_zero₁ (𝟙 constLine) rel01 i 0 zero_ne_one])

lemma incl_f_ne {n : ℤ} (hn : n ≠ 1) : incl.f n = 0 := by
  simp only [incl, mkHomFromSingle]
  rw [dif_neg hn]

lemma proj_f_ne {n : ℤ} (hn : n ≠ 0) : proj.f n = 0 := by
  simp only [proj, mkHomToSingle]
  rw [dif_neg hn]

lemma incl_f_one : incl.f 1 = iIso.hom ≫ jIso1.inv := by
  simp [incl, mkHomFromSingle_f, iIso, jIso1]

lemma proj_f_zero : proj.f 0 = jIso0.hom ≫ kIso.inv := by
  simp [proj, mkHomToSingle_f, jIso0, kIso]

def ses : ShortComplex (CochainComplex Rep ℤ) where
  f := incl
  g := proj
  zero := by
    apply HomologicalComplex.hom_ext
    intro n
    rw [comp_f, zero_f]
    by_cases h1 : n = 1
    · subst h1
      rw [proj_f_ne (one_ne_zero : (1 : ℤ) ≠ 0), comp_zero]
    · rw [incl_f_ne h1, zero_comp]

lemma J_d_01 : Jcomplex.d 0 1 = jIso0.hom ≫ jIso1.inv := by
  rw [double_d (𝟙 constLine) rel01 zero_ne_one]
  simp [jIso0, jIso1, Category.id_comp]

lemma ses_X1_eq : ses.X₁ = Icomplex := rfl

lemma ses_X2_eq : ses.X₂ = Jcomplex := rfl

lemma ses_X3_eq : ses.X₃ = Kcomplex := rfl

lemma ses_g_zero : ses.g.f 0 = jIso0.hom ≫ kIso.inv := by
  simp [ses, proj_f_zero]

lemma ses_d21 : ses.X₂.d 0 1 = jIso0.hom ≫ jIso1.inv := by
  simp [ses, J_d_01]

lemma ses_d31 : ses.X₃.d 0 1 = 0 :=
  ses_X3_eq.symm ▸ single_obj_d upZ (0 : ℤ) constLine (0 : ℤ) (1 : ℤ)

lemma isIso_proj0 : IsIso (jIso0.hom ≫ kIso.inv) := by
  refine ⟨kIso.hom ≫ jIso0.inv, ?_, ?_⟩
  · rw [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  · rw [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

lemma isIso_incl1 : IsIso (iIso.hom ≫ jIso1.inv) := by
  refine ⟨jIso1.hom ≫ iIso.inv, ?_, ?_⟩
  · rw [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  · rw [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

lemma deg0 : (ses.map (eval Rep upZ (0 : ℤ))).ShortExact := by
  set T := ses.map (eval Rep upZ (0 : ℤ))
  have hf : T.f = 0 := by
    have hT : T.f = incl.f 0 := rfl
    rw [hT]
    exact incl_f_ne (zero_ne_one : (0 : ℤ) ≠ 1)
  have hX1 : IsZero T.X₁ := by
    have : T.X₁ = Icomplex.X 0 := rfl
    rw [this]
    exact isZero_single_obj_X upZ (1 : ℤ) constLine 0 zero_ne_one
  have hTg : T.g = jIso0.hom ≫ kIso.inv := by
    have : T.g = proj.f 0 := rfl
    exact this.trans proj_f_zero
  haveI : IsIso T.g := by
    rw [hTg]
    exact isIso_proj0
  have hexact : T.Exact := (exact_iff_mono T hf).mpr inferInstance
  exact ShortExact.mk' hexact (hX1.mono T.f) inferInstance

lemma deg1 : (ses.map (eval Rep upZ (1 : ℤ))).ShortExact := by
  set T := ses.map (eval Rep upZ (1 : ℤ))
  have hg : T.g = 0 := by
    have hT : T.g = proj.f 1 := rfl
    rw [hT]
    exact proj_f_ne (one_ne_zero : (1 : ℤ) ≠ 0)
  have hX3 : IsZero T.X₃ := by
    have : T.X₃ = Kcomplex.X 1 := rfl
    rw [this]
    exact isZero_single_obj_X upZ (0 : ℤ) constLine 1 one_ne_zero
  have hTf : T.f = iIso.hom ≫ jIso1.inv := by
    have : T.f = incl.f 1 := rfl
    exact this.trans incl_f_one
  haveI : IsIso T.f := by
    rw [hTf]
    exact isIso_incl1
  have hexact : T.Exact := (exact_iff_epi T hg).mpr inferInstance
  exact ShortExact.mk' hexact inferInstance (hX3.epi T.g)

lemma degOther {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    (ses.map (eval Rep upZ n)).ShortExact := by
  set T := ses.map (eval Rep upZ n)
  have h1 : IsZero T.X₁ := by
    have : T.X₁ = Icomplex.X n := rfl
    rw [this]
    exact isZero_single_obj_X upZ (1 : ℤ) constLine n hn1
  have h2 : IsZero T.X₂ := by
    have : T.X₂ = Jcomplex.X n := rfl
    rw [this]
    exact isZero_double_X (𝟙 constLine) rel01 n hn0 hn1
  have h3 : IsZero T.X₃ := by
    have : T.X₃ = Kcomplex.X n := rfl
    rw [this]
    exact isZero_single_obj_X upZ (0 : ℤ) constLine n hn0
  exact ShortExact.mk' (exact_of_isZero_X₂ T h2) (h1.mono _) (h3.epi _)

lemma degreewise (n : ℤ) : (ses.map (eval Rep upZ n)).ShortExact := by
  by_cases h0 : n = 0
  · subst h0
    exact deg0
  · by_cases h1 : n = 1
    · subst h1
      exact deg1
    · exact degOther h0 h1

set_option synthInstance.maxHeartbeats 800000 in
lemma ses_shortExact : ses.ShortExact :=
  shortExact_of_degreewise_shortExact ses degreewise

open OMA.S_mo_472677 (IsBounded TermwiseInjective)

lemma I_bounded : IsBounded Icomplex := by
  refine ⟨1, 1, ?_⟩
  intro n hn
  have hn1 : n ≠ 1 := by omega
  simpa [Icomplex] using isZero_single_obj_X upZ (1 : ℤ) constLine n hn1

lemma J_bounded : IsBounded Jcomplex := by
  refine ⟨0, 1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  simpa [Jcomplex] using isZero_double_X (𝟙 constLine) rel01 n hn0 hn1

lemma K_bounded : IsBounded Kcomplex := by
  refine ⟨0, 0, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  simpa [Kcomplex] using isZero_single_obj_X upZ (0 : ℤ) constLine n hn0

lemma I_inj : TermwiseInjective Icomplex := by
  intro n
  by_cases hn : n = 1
  · subst hn
    exact Injective.of_iso iIso.symm injective_constLine
  · exact (isZero_single_obj_X upZ 1 constLine n hn).injective

lemma K_inj : TermwiseInjective Kcomplex := by
  intro n
  by_cases hn : n = 0
  · subst hn
    exact Injective.of_iso kIso.symm injective_constLine
  · exact (isZero_single_obj_X upZ 0 constLine n hn).injective

lemma J_inj : TermwiseInjective Jcomplex := by
  intro n
  by_cases h0 : n = 0
  · subst h0
    exact Injective.of_iso jIso0.symm injective_constLine
  · by_cases h1 : n = 1
    · subst h1
      exact Injective.of_iso jIso1.symm injective_constLine
    · exact (isZero_double_X (𝟙 constLine) rel01 n h0 h1).injective

lemma not_isZero_line : ¬ IsZero line := by
  intro h
  have hid : 𝟙 line = 0 := (IsZero.iff_id_eq_zero line).mp h
  have hlin : LinearMap.id (R := ZMod 2) (M := ZMod 2) = 0 := by
    have h' := congrArg (fun e : line ⟶ line => e.hom.hom) hid
    simpa [FGModuleCat.hom_hom_id] using h'
  have h1 : ((1 : ZMod 2) = 0) := by
    have := congrFun (congrArg DFunLike.coe hlin) (1 : ZMod 2)
    simpa using this
  exact one_ne_zero h1

-- A cochain-map section of `proj` forces the identity of `constLine` to be zero.
lemma id_eq_zero_of_splitting (σ : ses.Splitting) : 𝟙 (ses.X₃.X 0) = 0 :=
  let hs0 : σ.s.f 0 ≫ ses.g.f 0 = 𝟙 (ses.X₃.X 0) :=
    HomologicalComplex.congr_hom σ.s_g 0
  let hsq : σ.s.f 0 ≫ ses.X₂.d 0 1 = 0 :=
    (σ.s.comm 0 1).trans
      ((congrArg (· ≫ σ.s.f 1) ses_d31).trans (zero_comp (f := σ.s.f 1)))
  let hsq' : σ.s.f 0 ≫ (jIso0.hom ≫ jIso1.inv) = 0 :=
    (congrArg (σ.s.f 0 ≫ ·) ses_d21).symm.trans hsq
  let hsq'' : (σ.s.f 0 ≫ jIso0.hom) ≫ jIso1.inv = 0 :=
    (Category.assoc (σ.s.f 0) jIso0.hom jIso1.inv).symm.trans hsq'
  let hcancel : σ.s.f 0 ≫ jIso0.hom = 0 :=
    (cancel_mono jIso1.inv).mp (hsq''.trans (zero_comp (f := jIso1.inv)).symm)
  let hzero : σ.s.f 0 ≫ (jIso0.hom ≫ kIso.inv) = 0 :=
    (Category.assoc (σ.s.f 0) jIso0.hom kIso.inv).symm.trans
      ((congrArg (· ≫ kIso.inv) hcancel).trans (zero_comp (f := kIso.inv)))
  let hleft : σ.s.f 0 ≫ ses.g.f 0 = 0 :=
    (congrArg (σ.s.f 0 ≫ ·) ses_g_zero).trans hzero
  hs0.symm.trans hleft

lemma not_isZero_constLine : ¬ IsZero constLine := by
  intro h
  have hid : 𝟙 constLine = 0 := (IsZero.iff_id_eq_zero constLine).mp h
  have hidline : 𝟙 line = 0 := by
    simpa using congrArg (fun e : constLine ⟶ constLine => e.app (1 : Fin 2)) hid
  exact not_isZero_line ((IsZero.iff_id_eq_zero line).mpr hidline)

end Cex

set_option synthInstance.maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472677.main) := by
  intro H
  obtain ⟨σ⟩ := H (Fin 2) (ZMod 2) Cex.ses Cex.ses_shortExact
      (Cex.ses_X1_eq ▸ Cex.I_bounded) (Cex.ses_X2_eq ▸ Cex.J_bounded)
      (Cex.ses_X3_eq ▸ Cex.K_bounded) (Cex.ses_X1_eq ▸ Cex.I_inj)
      (Cex.ses_X2_eq ▸ Cex.J_inj) (Cex.ses_X3_eq ▸ Cex.K_inj)
  have hid : 𝟙 (Cex.ses.X₃.X 0) = 0 := Cex.id_eq_zero_of_splitting σ
  have hK : IsZero (Cex.Kcomplex.X 0) :=
    (congrArg (fun C => IsZero (C.X 0)) Cex.ses_X3_eq).mp
      ((IsZero.iff_id_eq_zero _).mpr hid)
  exact Cex.not_isZero_constLine (IsZero.of_iso hK Cex.kIso.symm)

end
