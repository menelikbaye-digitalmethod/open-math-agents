import OMAStatements.S_mo_382728

namespace OMA
open S_mo_382728 CategoryTheory Limits Pretriangulated ZeroObject

private noncomputable def q0 {A : Type} [Ring A]
    {P K : CochainComplex (ModuleCat A) ℤ} (f : P ⟶ K)
    (L : CochainComplex (ModuleCat A) ℤ) :
    CochainComplex.HomComplex K L ⟶ CochainComplex.HomComplex P L where
  f n := AddCommGrpCat.ofHom
    { toFun := fun γ => (CochainComplex.HomComplex.Cochain.ofHom f).comp γ (zero_add n)
      map_add' := fun γ₁ γ₂ => CochainComplex.HomComplex.Cochain.comp_add _ γ₁ γ₂ (zero_add n)
      map_zero' := CochainComplex.HomComplex.Cochain.comp_zero _ (zero_add n) }
  comm' n m _ := by
    ext γ
    exact CochainComplex.HomComplex.δ_ofHom_comp f γ m

private lemma q1 {A : Type} [Ring A]
    (K L : CochainComplex (ModuleCat A) ℤ) :
    q0 (𝟙 K) L = 𝟙 (CochainComplex.HomComplex K L) := by
  ext n γ
  exact CochainComplex.HomComplex.Cochain.id_comp γ

private lemma q2 {A : Type} [Ring A]
    {P K M : CochainComplex (ModuleCat A) ℤ} (f : P ⟶ K) (g : K ⟶ M)
    (L : CochainComplex (ModuleCat A) ℤ) :
    q0 (f ≫ g) L = q0 g L ≫ q0 f L := by
  ext n γ
  let γ' : CochainComplex.HomComplex.Cochain M L n := γ
  change (CochainComplex.HomComplex.Cochain.ofHom (f ≫ g)).comp γ' (zero_add n) =
    (CochainComplex.HomComplex.Cochain.ofHom f).comp
      ((CochainComplex.HomComplex.Cochain.ofHom g).comp γ' (zero_add n)) (zero_add n)
  have hof : CochainComplex.HomComplex.Cochain.ofHom (f ≫ g) =
      (CochainComplex.HomComplex.Cochain.ofHom f).comp
        (CochainComplex.HomComplex.Cochain.ofHom g) (zero_add 0) := by
    ext p
    simp
  rw [hof, CochainComplex.HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]

private noncomputable def q3 {A : Type} [Ring A]
    {P K : CochainComplex (ModuleCat A) ℤ} {f₁ f₂ : P ⟶ K}
    (h : Homotopy f₁ f₂) (L : CochainComplex (ModuleCat A) ℤ) :
    Homotopy (q0 f₁ L) (q0 f₂ L) where
  hom i j :=
    if hij : j + 1 = i then
      AddCommGrpCat.ofHom
        { toFun := fun γ =>
            i.negOnePow • (CochainComplex.HomComplex.Cochain.ofHomotopy h).comp γ (by lia)
          map_add' := fun γ₁ γ₂ => by simp
          map_zero' := by simp }
    else 0
  zero i j hij := dif_neg hij
  comm n := by
    ext γ
    have h₁ : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
    have h₂ : (ComplexShape.up ℤ).Rel n (n + 1) := by simp
    let γ' : CochainComplex.HomComplex.Cochain K L n := γ
    rw [AddCommGrpCat.hom_add_apply, AddCommGrpCat.hom_add_apply,
      dNext_eq _ h₂, prevD_eq _ h₁]
    erw [dif_pos (show n + 1 = n + 1 from rfl), dif_pos (show (n - 1) + 1 = n from by lia)]
    have hδ := CochainComplex.HomComplex.δ_comp
      (CochainComplex.HomComplex.Cochain.ofHomotopy h) γ' (show (-1 : ℤ) + n = n - 1 by lia)
      0 (n + 1) n (by lia) (neg_add_cancel 1) rfl
    rw [CochainComplex.HomComplex.δ_ofHomotopy h] at hδ
    have h_eq : (CochainComplex.HomComplex.Cochain.ofHom f₁).comp γ' (zero_add n) =
        (n + 1).negOnePow • (CochainComplex.HomComplex.Cochain.ofHomotopy h).comp
          (CochainComplex.HomComplex.δ n (n + 1) γ') (by lia) +
        CochainComplex.HomComplex.δ (n - 1) n
          (n.negOnePow • (CochainComplex.HomComplex.Cochain.ofHomotopy h).comp γ' (by lia)) +
        (CochainComplex.HomComplex.Cochain.ofHom f₂).comp γ' (zero_add n) := by
      rw [CochainComplex.HomComplex.δ_units_smul, hδ]
      simp only [smul_add, smul_smul, Int.units_mul_self, one_smul,
        CochainComplex.HomComplex.Cochain.sub_comp, Int.negOnePow_succ, Units.neg_smul]
      abel
    exact h_eq

private noncomputable def q4 {A B : Type} [Ring A] [Ring B]
    (K : CochainComplex (ModuleCat A) ℤ) (X : BimoduleComplex A B) :
    ((forget₂ (ModuleCat Bᵐᵒᵖ) AddCommGrpCat).mapHomologicalComplex _).obj
      (homComplexBimodule K X) ≅ CochainComplex.HomComplex K X.complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => AddEquiv.toAddCommGrpIso (AddEquiv.refl (CochainComplex.HomComplex.Cochain K X.complex n)))
    (fun _ _ _ => rfl)

private lemma q5 {A B : Type} [Ring A] [Ring B]
    {P K : CochainComplex (ModuleCat A) ℤ} (f : P ⟶ K) (X : BimoduleComplex A B) :
    QuasiIso (precompBimodule f X) ↔ QuasiIso (q0 f X.complex) := by
  let F := forget₂ (ModuleCat Bᵐᵒᵖ) AddCommGrpCat
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology (precompBimodule f X) F]
  have hcomp : q0 f X.complex =
      (q4 K X).inv ≫
        (F.mapHomologicalComplex _).map (precompBimodule f X) ≫
        (q4 P X).hom := by
    ext n γ
    rfl
  constructor
  · intro h
    rw [hcomp]
    infer_instance
  · intro h
    have h1 : (F.mapHomologicalComplex _).map (precompBimodule f X) =
        (q4 K X).hom ≫ q0 f X.complex ≫
          (q4 P X).inv := by
      ext n γ
      rfl
    rw [h1]
    infer_instance

private lemma q6 {A : Type} [Ring A]
    {P P₀ : CochainComplex (ModuleCat A) ℤ} {G : ModuleCat A}
    (ε : P ⟶ (CochainComplex.singleFunctor (ModuleCat A) 0).obj G)
    (ε₀ : P₀ ⟶ (CochainComplex.singleFunctor (ModuleCat A) 0).obj G)
    [P.IsStrictlyLE 0] [∀ n, Projective (P.X n)] [QuasiIso ε]
    [P₀.IsStrictlyLE 0] [∀ n, Projective (P₀.X n)] [QuasiIso ε₀]
    (L : CochainComplex (ModuleCat A) ℤ) (hL : QuasiIso (q0 ε₀ L)) :
    QuasiIso (q0 ε L) := by
  let := HasDerivedCategory.standard (ModuleCat A)
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P 0
  have : P₀.IsKProjective := CochainComplex.isKProjective_of_projective P₀ 0
  let α : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj P₀ :=
    DerivedCategory.Q.map ε ≫ inv (DerivedCategory.Q.map ε₀)
  obtain ⟨h', hh'⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P
    ((HomotopyCategory.quotient _ _).obj P₀)).surjective
    ((DerivedCategory.quotientCompQhIso (ModuleCat A)).hom.app P ≫ α ≫
      (DerivedCategory.quotientCompQhIso (ModuleCat A)).inv.app P₀)
  obtain ⟨h, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective h'
  have hQh : DerivedCategory.Q.map h = α := by
    rw [← cancel_epi ((DerivedCategory.quotientCompQhIso (ModuleCat A)).hom.app P)]
    have hnat := (DerivedCategory.quotientCompQhIso (ModuleCat A)).hom.naturality h
    dsimp at hnat
    rw [hh', Category.assoc, Category.assoc, Iso.inv_hom_id_app] at hnat
    erw [Category.comp_id] at hnat
    exact hnat.symm
  have hq_h : QuasiIso h := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, hQh]
    infer_instance
  have heq_ε : DerivedCategory.Q.map (h ≫ ε₀) = DerivedCategory.Q.map ε := by
    rw [Functor.map_comp, hQh]
    simp [α]
  have hhom_ε : (HomotopyCategory.quotient _ _).map (h ≫ ε₀) =
      (HomotopyCategory.quotient _ _).map ε := by
    apply (CochainComplex.IsKProjective.Qh_map_bijective P _).injective
    rw [← Functor.comp_map, ← Functor.comp_map,
      ← cancel_mono ((DerivedCategory.quotientCompQhIso (ModuleCat A)).hom.app _),
      (DerivedCategory.quotientCompQhIso (ModuleCat A)).hom.naturality,
      (DerivedCategory.quotientCompQhIso (ModuleCat A)).hom.naturality,
      heq_ε]
  have Hε : Homotopy (h ≫ ε₀) ε := HomotopyCategory.homotopyOfEq _ _ hhom_ε
  have hh_he : HomologicalComplex.homotopyEquivalences (ModuleCat A) (.up ℤ) h :=
    (CochainComplex.IsKProjective.quasiIso_iff h).mp hq_h
  obtain ⟨e, rfl⟩ := hh_he
  let e_pre : HomotopyEquiv (CochainComplex.HomComplex P₀ L) (CochainComplex.HomComplex P L) :=
    { hom := q0 e.hom L
      inv := q0 e.inv L
      homotopyHomInvId := by
        rw [← q2, ← q1]
        exact q3 e.homotopyInvHomId L
      homotopyInvHomId := by
        rw [← q2, ← q1]
        exact q3 e.homotopyHomInvId L }
  let := HasDerivedCategory.standard AddCommGrpCat
  have hq_pre_h : QuasiIso (q0 e.hom L) := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    refine ⟨⟨DerivedCategory.Q.map e_pre.inv, ?_, ?_⟩⟩
    · have h1 : DerivedCategory.Q.map (e_pre.hom ≫ e_pre.inv) =
          DerivedCategory.Q.map (𝟙 (P₀.HomComplex L)) := by
        have hnat1 := (DerivedCategory.quotientCompQhIso AddCommGrpCat).hom.naturality
          (e_pre.hom ≫ e_pre.inv)
        have hnat2 := (DerivedCategory.quotientCompQhIso AddCommGrpCat).hom.naturality
          (𝟙 (P₀.HomComplex L))
        dsimp at hnat1 hnat2
        rw [HomotopyCategory.eq_of_homotopy _ _ e_pre.homotopyHomInvId] at hnat1
        rw [← cancel_epi ((DerivedCategory.quotientCompQhIso AddCommGrpCat).hom.app _),
          ← hnat1, hnat2]
      rw [← Functor.map_comp]
      change DerivedCategory.Q.map (e_pre.hom ≫ e_pre.inv) = 𝟙 _
      rw [h1, CategoryTheory.Functor.map_id]
    · have h2 : DerivedCategory.Q.map (e_pre.inv ≫ e_pre.hom) =
          DerivedCategory.Q.map (𝟙 (P.HomComplex L)) := by
        have hnat1 := (DerivedCategory.quotientCompQhIso AddCommGrpCat).hom.naturality
          (e_pre.inv ≫ e_pre.hom)
        have hnat2 := (DerivedCategory.quotientCompQhIso AddCommGrpCat).hom.naturality
          (𝟙 (P.HomComplex L))
        dsimp at hnat1 hnat2
        rw [HomotopyCategory.eq_of_homotopy _ _ e_pre.homotopyInvHomId] at hnat1
        rw [← cancel_epi ((DerivedCategory.quotientCompQhIso AddCommGrpCat).hom.app _),
          ← hnat1, hnat2]
      rw [← Functor.map_comp]
      change DerivedCategory.Q.map (e_pre.inv ≫ e_pre.hom) = 𝟙 _
      rw [h2, CategoryTheory.Functor.map_id]
  have hq_comp : QuasiIso (q0 (e.hom ≫ ε₀) L) := by
    rw [q2]
    infer_instance
  have hHpre : Homotopy (q0 (e.hom ≫ ε₀) L) (q0 ε L) :=
    q3 Hε L
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  have hQeq : DerivedCategory.Q.map (q0 (e.hom ≫ ε₀) L) =
      DerivedCategory.Q.map (q0 ε L) := by
    have hnat1 := (DerivedCategory.quotientCompQhIso AddCommGrpCat).hom.naturality
      (q0 (e.hom ≫ ε₀) L)
    have hnat2 := (DerivedCategory.quotientCompQhIso AddCommGrpCat).hom.naturality
      (q0 ε L)
    dsimp at hnat1 hnat2
    rw [HomotopyCategory.eq_of_homotopy _ _ hHpre] at hnat1
    rw [← cancel_epi ((DerivedCategory.quotientCompQhIso AddCommGrpCat).hom.app _),
      ← hnat1, hnat2]
  rw [← hQeq, DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact hq_comp

private lemma q7 {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℤ) (i : ℤ) (h : IsZero (K.X i)) : K.ExactAt i := by
  rw [HomologicalComplex.exactAt_iff, ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← cancel_epi ((K.sc i).homologyπ), Limits.comp_zero]
  have hcyc : IsZero ((K.sc i).cycles) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_mono ((K.sc i).iCycles)]
    exact h.eq_of_tgt _ _
  exact hcyc.eq_of_src _ _

private noncomputable def q8 {A : Type} [Ring A]
    (T : CochainComplex (ModuleCat A) ℤ) : CochainComplex (ModuleCat A) ℤ where
  X n := if n ≤ 0 then T.X (n - 1) else 0
  d n m :=
    if hn : n ≤ 0 then
      if hm : m ≤ 0 then
        eqToHom (if_pos hn) ≫ T.d (n - 1) (m - 1) ≫ eqToHom (if_pos hm).symm
      else 0
    else 0
  shape n m hnm := by
    by_cases hn : n ≤ 0
    · by_cases hm : m ≤ 0
      · simp [hn, hm]
        rw [T.shape (n - 1) (m - 1) (fun h => hnm (by
          change n + 1 = m
          change (n - 1) + 1 = m - 1 at h
          lia))]
      · simp [hn, hm]
    · simp [hn]
  d_comp_d' n₀ n₁ n₂ _ _ := by
    by_cases h0 : n₀ ≤ 0
    · by_cases h1 : n₁ ≤ 0
      · by_cases h2 : n₂ ≤ 0
        · simp [h0, h1, h2]
        · simp [h0, h1, h2]
      · simp [h0, h1]
    · simp [h0]

private lemma q9 {A : Type} [Ring A]
    (T : CochainComplex (ModuleCat A) ℤ) : (q8 T).IsStrictlyLE 0 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  change IsZero (if i ≤ 0 then T.X (i - 1) else 0)
  rw [if_neg (by lia)]
  exact isZero_zero _

private lemma q10 {A : Type} [Ring A]
    (T : CochainComplex (ModuleCat A) ℤ) (hT : ∀ n : ℤ, Projective (T.X n)) (n : ℤ) :
    Projective ((q8 T).X n) := by
  change Projective (if n ≤ 0 then T.X (n - 1) else 0)
  by_cases hn : n ≤ 0
  · rw [if_pos hn]; exact hT (n - 1)
  · rw [if_neg hn]; infer_instance

private lemma q11 {A : Type} [Ring A]
    (T : CochainComplex (ModuleCat A) ℤ) :
    (q8 T).X 0 = T.X (-1) := by
  simp [q8]

private lemma q12 {A : Type} [Ring A]
    (T : CochainComplex (ModuleCat A) ℤ) :
    (q8 T).X (-1) = T.X (-2) := by
  simp [q8]

private noncomputable def q13 {A : Type} [Ring A]
    (T : CochainComplex (ModuleCat A) ℤ) {G : ModuleCat A} (eG : G ≅ T.cycles 0) :
    q8 T ⟶ (CochainComplex.singleFunctor (ModuleCat A) 0).obj G :=
  HomologicalComplex.mkHomToSingle
    (eqToHom (q11 T) ≫ T.toCycles (-1) 0 ≫ eG.inv)
    (fun i hi => by
      change i + 1 = 0 at hi
      obtain rfl : i = -1 := by lia
      have hsub : (q8 T).d (-1) 0 ≫
          eqToHom (q11 T) ≫
          T.toCycles (-1) 0 ≫ eG.inv =
          eqToHom (q12 T) ≫
          T.d (-2) (-1) ≫ T.toCycles (-1) 0 ≫ eG.inv := by
        simp [q8]
      rw [hsub, HomologicalComplex.d_toCycles_assoc, Limits.zero_comp, Limits.comp_zero])

private noncomputable def q14 {A : Type} [Ring A] (G : ModuleCat A) :
    ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G).X 0 ≅ G :=
  HomologicalComplex.singleObjXSelf (.up ℤ) 0 G

private lemma q15 {A : Type} [Ring A]
    (T : CochainComplex (ModuleCat A) ℤ) (hTex : ∀ n : ℤ, T.ExactAt n)
    {G : ModuleCat A} (eG : G ≅ T.cycles 0) :
    Epi ((q13 T eG).f 0) ∧
      ∀ (x : (q8 T).X 0),
        (q13 T eG).f 0 x = 0 →
        ∃ y : (q8 T).X (-1), (q8 T).d (-1) 0 y = x := by
  have hprev : (ComplexShape.up ℤ).prev 0 = (-1 : ℤ) := by simp
  have hepiT : Epi (T.toCycles (-1) 0) := by
    rw [← hprev]
    exact (hTex 0).epi_toCycles
  have hfeq : (q13 T eG).f 0 =
      eqToHom (q11 T) ≫
        T.toCycles (-1) 0 ≫ eG.inv ≫ (q14 G).inv := by
    dsimp [q13, q14]
    rw [HomologicalComplex.mkHomToSingle_f]
    simp only [Category.assoc]
    rfl
  constructor
  · refine ⟨fun {Z} g₁ g₂ hg => ?_⟩
    rw [hfeq] at hg
    simp only [Category.assoc] at hg
    have hg1 := (cancel_epi (eqToHom (q11 T))).mp hg
    have hg2 := hepiT.left_cancellation _ _ hg1
    exact (cancel_epi (eG.inv ≫ (q14 G).inv)).mp
      (by simpa [Category.assoc] using hg2)
  · intro x hx
    have hcomp0 : (q13 T eG).f 0 ≫
        (q14 G).hom ≫ eG.hom =
        eqToHom (q11 T) ≫ T.toCycles (-1) 0 := by
      rw [hfeq]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    have hx1 : (T.toCycles (-1) 0) (eqToHom (q11 T) x) = 0 := by
      have h0 := congrArg (fun u =>
        ((q14 G).hom ≫ eG.hom) u) hx
      change ((q13 T eG).f 0 ≫
        (q14 G).hom ≫ eG.hom) x =
        ((q14 G).hom ≫ eG.hom) 0 at h0
      rw [map_zero, hcomp0, ConcreteCategory.comp_apply] at h0
      exact h0
    have hx2 : T.d (-1) 0 (eqToHom (q11 T) x) = 0 := by
      have := congrArg (T.iCycles 0) hx1
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, map_zero] at this
      exact this
    have hT1 : (T.sc' (-2) (-1) 0).Exact := by
      simpa [HomologicalComplex.exactAt_iff'] using hTex (-1)
    rw [ShortComplex.moduleCat_exact_iff] at hT1
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'] at hT1
    obtain ⟨y, hy⟩ := hT1 (eqToHom (q11 T) x) hx2
    refine ⟨eqToHom (q12 T).symm y, ?_⟩
    have hact : ((q8 T).d (-1) 0)
        (eqToHom (q12 T).symm y) =
        eqToHom (q11 T).symm (T.d (-2) (-1) y) := by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
      congr 1
    calc ((q8 T).d (-1) 0) (eqToHom (q12 T).symm y)
        = eqToHom (q11 T).symm (T.d (-2) (-1) y) := hact
      _ = eqToHom (q11 T).symm
            (eqToHom (q11 T) x) := congrArg _ hy
      _ = (eqToHom (q11 T) ≫
            eqToHom (q11 T).symm) x :=
          (ConcreteCategory.comp_apply _ _ x).symm
      _ = x := by rw [eqToHom_trans, eqToHom_refl]; rfl

private lemma q16 {A : Type} [Ring A]
    (T : CochainComplex (ModuleCat A) ℤ) (hTex : ∀ n : ℤ, T.ExactAt n)
    {G : ModuleCat A} (eG : G ≅ T.cycles 0) :
    QuasiIso (q13 T eG) := by
  refine ⟨fun n => ?_⟩
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have h1 : (q8 T).ExactAt n := by
      rw [HomologicalComplex.exactAt_iff' (q8 T) (n - 1) n (n + 1) (by simp) (by simp)]
      have hT1 : (T.sc' (n - 1 - 1) (n - 1) (n + 1 - 1)).Exact := by
        have hx := hTex (n - 1)
        rw [HomologicalComplex.exactAt_iff' _ (n - 1 - 1) (n - 1) (n + 1 - 1)
          (by simp) (by simp)] at hx
        exact hx
      have hn1 : n - 1 ≤ 0 := by omega
      have hn0 : n ≤ 0 := by omega
      have hn_p1 : n + 1 ≤ 0 := by omega
      have hiso : (q8 T).sc' (n - 1) n (n + 1) ≅
          T.sc' (n - 1 - 1) (n - 1) (n + 1 - 1) := by
        refine ShortComplex.isoMk
          (eqToIso (show ((q8 T).sc' (n - 1) n (n + 1)).X₁ =
            (T.sc' (n - 1 - 1) (n - 1) (n + 1 - 1)).X₁ from if_pos hn1))
          (eqToIso (show ((q8 T).sc' (n - 1) n (n + 1)).X₂ =
            (T.sc' (n - 1 - 1) (n - 1) (n + 1 - 1)).X₂ from if_pos hn0))
          (eqToIso (show ((q8 T).sc' (n - 1) n (n + 1)).X₃ =
            (T.sc' (n - 1 - 1) (n - 1) (n + 1 - 1)).X₃ from if_pos hn_p1)) ?_ ?_
        · dsimp [q8, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
          rw [dif_pos hn1, dif_pos hn0]
          simp
        · dsimp [q8, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
          rw [dif_pos hn0, dif_pos hn_p1]
          simp
      exact (ShortComplex.exact_iff_of_iso hiso).mpr hT1
    have h2 : ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G).ExactAt n :=
      q7 _ n
        (HomologicalComplex.isZero_single_obj_X _ 0 G n (by omega))
    exact (quasiIsoAt_iff_exactAt _ n h1).mpr h2
  · rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp)]
    let S₁ := (q8 T).sc' (-1) 0 1
    let S₂ := ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G).sc' (-1) 0 1
    have hg₁ : S₁.g = 0 := by
      have := q9 T
      apply (CochainComplex.isZero_of_isStrictlyLE (q8 T) 0 1 (by omega)).eq_of_tgt
    have hf₂ : S₂.f = 0 := by
      change ((HomologicalComplex.single (ModuleCat A) (ComplexShape.up ℤ) 0).obj G).d (-1) 0 = 0
      exact (HomologicalComplex.isZero_single_obj_X _ 0 G (-1) (by omega)).eq_of_src _ _
    have hg₂ : S₂.g = 0 := by
      change ((HomologicalComplex.single (ModuleCat A) (ComplexShape.up ℤ) 0).obj G).d 0 1 = 0
      exact (HomologicalComplex.isZero_single_obj_X _ 0 G 1 (by omega)).eq_of_tgt _ _
    let β_sc := (HomologicalComplex.shortComplexFunctor' (ModuleCat A)
      (ComplexShape.up ℤ) (-1) 0 1).map (q13 T eG)
    change ShortComplex.QuasiIso β_sc
    rw [ShortComplex.quasiIso_iff_isIso_descOpcycles β_sc hg₁ hf₂ hg₂]
    rw [ConcreteCategory.isIso_iff_bijective]
    obtain ⟨hepi, hker⟩ := q15 T hTex eG
    have hsurj_f0 : Function.Surjective ((q13 T eG).f 0) :=
      (ModuleCat.epi_iff_surjective _).mp hepi
    constructor
    · intro x y hxy
      obtain ⟨x', rfl⟩ := (ModuleCat.epi_iff_surjective S₁.pOpcycles).mp inferInstance x
      obtain ⟨y', rfl⟩ := (ModuleCat.epi_iff_surjective S₁.pOpcycles).mp inferInstance y
      have hk : S₁.f ≫ β_sc.τ₂ = 0 :=
        β_sc.comm₁₂.symm.trans (by rw [hf₂, Limits.comp_zero])
      have hdiff : (S₁.descOpcycles β_sc.τ₂ hk) (S₁.pOpcycles (x' - y')) = 0 := by
        rw [map_sub, map_sub, hxy, sub_self]
      let x₀ : ↑((q8 T).X 0) := x' - y'
      have hdiff' : (q13 T eG).f 0 x₀ = 0 := by
        refine Eq.trans ?_ hdiff
        change β_sc.τ₂ (x' - y') = (S₁.pOpcycles ≫ S₁.descOpcycles β_sc.τ₂ _) (x' - y')
        rw [ShortComplex.p_descOpcycles]
      obtain ⟨z, hz⟩ := hker x₀ hdiff'
      have hmem : x' - y' ∈ LinearMap.range S₁.f.hom := ⟨z, hz⟩
      exact (S₁.moduleCat_pOpcycles_eq_iff x' y').mpr hmem
    · intro y
      obtain ⟨x, rfl⟩ := hsurj_f0 y
      let x' : ↑S₁.X₂ := x
      refine ⟨S₁.pOpcycles x', ?_⟩
      change (S₁.pOpcycles ≫ S₁.descOpcycles _ _) x' = _
      rw [ShortComplex.p_descOpcycles]
      rfl
  · have := q9 T
    have h1 : (q8 T).ExactAt n :=
      q7 _ n
        (CochainComplex.isZero_of_isStrictlyLE (q8 T) 0 n hn)
    have h2 : ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G).ExactAt n :=
      q7 _ n
        (HomologicalComplex.isZero_single_obj_X _ 0 G n (by lia))
    exact (quasiIsoAt_iff_exactAt _ n h1).mpr h2

private lemma q17 {A : Type} [Ring A]
    (K : CochainComplex (ModuleCat A) ℤ) (Q : ModuleCat A) {n : ℤ}
    (γ : CochainComplex.HomComplex.Cochain K ((CochainComplex.singleFunctor (ModuleCat A) 0).obj Q) n)
    {p q : ℤ} (hpq : p + n = q) (hq : q ≠ 0) : γ.v p q hpq = 0 :=
  (HomologicalComplex.isZero_single_obj_X _ 0 Q q hq).eq_of_tgt _ _

private lemma q18 {A : Type} [Ring A]
    (T : CochainComplex (ModuleCat A) ℤ) (hTex : ∀ n : ℤ, T.ExactAt n)
    {G : ModuleCat A} (eG : G ≅ T.cycles 0)
    (Q : ModuleCat A) (hTQ : ∀ n : ℤ,
      (CochainComplex.HomComplex T ((CochainComplex.singleFunctor (ModuleCat A) 0).obj Q)).ExactAt n) :
    QuasiIso (q0 (q13 T eG)
      ((CochainComplex.singleFunctor (ModuleCat A) 0).obj Q)) := by
  let S₀ := (CochainComplex.singleFunctor (ModuleCat A) 0).obj Q
  let P₀ := q8 T
  let ε₀ := q13 T eG
  refine ⟨fun n => ?_⟩
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hz1 : IsZero ((CochainComplex.HomComplex ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G) S₀).X n) := by
      rw [AddCommGrpCat.isZero_iff_subsingleton]
      refine ⟨fun γ₁ γ₂ => CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_⟩
      by_cases hq : q = 0
      · subst hq
        have hp : p ≠ 0 := by lia
        exact (HomologicalComplex.isZero_single_obj_X _ 0 G p hp).eq_of_src _ _
      · rw [q17 _ Q γ₁ hpq hq,
          q17 _ Q γ₂ hpq hq]
    have hz2 : IsZero ((CochainComplex.HomComplex P₀ S₀).X n) := by
      rw [AddCommGrpCat.isZero_iff_subsingleton]
      refine ⟨fun γ₁ γ₂ => CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_⟩
      by_cases hq : q = 0
      · subst hq
        have hp : 0 < p := by lia
        have := q9 T
        exact (CochainComplex.isZero_of_isStrictlyLE (q8 T) 0 p hp).eq_of_src _ _
      · rw [q17 _ Q γ₁ hpq hq,
          q17 _ Q γ₂ hpq hq]
    exact (quasiIsoAt_iff_exactAt _ n
      (q7 _ n hz1)).mpr
      (q7 _ n hz2)
  · rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp)]
    let K₁ := (CochainComplex.HomComplex ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G) S₀).sc' (-1) 0 1
    let K₂ := (CochainComplex.HomComplex P₀ S₀).sc' (-1) 0 1
    have hz_neg : IsZero K₁.X₁ := by
      rw [AddCommGrpCat.isZero_iff_subsingleton]
      refine ⟨fun γ₁ γ₂ => CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_⟩
      by_cases hq : q = 0
      · subst hq
        exact (HomologicalComplex.isZero_single_obj_X _ 0 G p (by omega)).eq_of_src _ _
      · rw [q17 _ Q γ₁ hpq hq,
          q17 _ Q γ₂ hpq hq]
    have hz_pos : IsZero K₁.X₃ := by
      rw [AddCommGrpCat.isZero_iff_subsingleton]
      refine ⟨fun γ₁ γ₂ => CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_⟩
      by_cases hq : q = 0
      · subst hq
        exact (HomologicalComplex.isZero_single_obj_X _ 0 G p (by omega)).eq_of_src _ _
      · rw [q17 _ Q γ₁ hpq hq,
          q17 _ Q γ₂ hpq hq]
    have hz2_neg : IsZero K₂.X₁ := by
      rw [AddCommGrpCat.isZero_iff_subsingleton]
      refine ⟨fun γ₁ γ₂ => CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_⟩
      by_cases hq : q = 0
      · subst hq
        have := q9 T
        exact (CochainComplex.isZero_of_isStrictlyLE (q8 T) 0 p (by lia)).eq_of_src _ _
      · rw [q17 _ Q γ₁ hpq hq,
          q17 _ Q γ₂ hpq hq]
    have hf₁ : K₁.f = 0 := hz_neg.eq_of_src _ _
    have hg₁ : K₁.g = 0 := hz_pos.eq_of_tgt _ _
    have hf₂ : K₂.f = 0 := hz2_neg.eq_of_src _ _
    let α := (HomologicalComplex.shortComplexFunctor' AddCommGrpCat
      (ComplexShape.up ℤ) (-1) 0 1).map (q0 ε₀ S₀)
    change ShortComplex.QuasiIso α
    rw [ShortComplex.quasiIso_iff_isIso_liftCycles α hf₁ hg₁ hf₂]
    have hcomp_iso : IsIso (K₂.liftCycles α.τ₂
          (by rw [ShortComplex.Hom.comm₂₃, hg₁, Limits.zero_comp]) ≫ K₂.abCyclesIso.hom) ↔
        IsIso (K₂.liftCycles α.τ₂
          (by rw [ShortComplex.Hom.comm₂₃, hg₁, Limits.zero_comp])) := by
      constructor
      · intro h
        exact IsIso.of_isIso_comp_right _ K₂.abCyclesIso.hom
      · intro h
        infer_instance
    rw [← hcomp_iso, ConcreteCategory.isIso_iff_bijective]
    obtain ⟨hepi, hker⟩ := q15 T hTex eG
    have hsurj_ε : Function.Surjective (ε₀.f 0) := (ModuleCat.epi_iff_surjective _).mp hepi
    constructor
    · intro γ₁ γ₂ hγ
      have hγ' : K₂.liftCycles α.τ₂ (by rw [ShortComplex.Hom.comm₂₃, hg₁, Limits.zero_comp]) γ₁ =
          K₂.liftCycles α.τ₂ (by rw [ShortComplex.Hom.comm₂₃, hg₁, Limits.zero_comp]) γ₂ :=
        (AddCommGrpCat.mono_iff_injective K₂.abCyclesIso.hom).mp inferInstance
          (by rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hγ; exact hγ)
      have hγ'' : α.τ₂ γ₁ = α.τ₂ γ₂ := by
        have := congrArg K₂.iCycles hγ'
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ShortComplex.liftCycles_i] at this
        exact this
      change CochainComplex.HomComplex.Cochain
        ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G) S₀ 0 at γ₁ γ₂
      have hv := CochainComplex.HomComplex.Cochain.congr_v hγ'' 0 0 (add_zero 0)
      change ((CochainComplex.HomComplex.Cochain.ofHom ε₀).comp γ₁ (zero_add 0)).v 0 0 (add_zero 0) =
        ((CochainComplex.HomComplex.Cochain.ofHom ε₀).comp γ₂ (zero_add 0)).v 0 0 (add_zero 0) at hv
      rw [CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
        CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
        CochainComplex.HomComplex.Cochain.ofHom_v] at hv
      have hv0 : γ₁.v 0 0 (add_zero 0) = γ₂.v 0 0 (add_zero 0) :=
        (cancel_epi (ε₀.f 0)).mp hv
      refine CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_
      by_cases hq : q = 0
      · subst hq
        obtain rfl : p = 0 := by omega
        exact hv0
      · rw [q17 _ Q γ₁ hpq hq,
          q17 _ Q γ₂ hpq hq]
    · intro ⟨β, hβ⟩
      change CochainComplex.HomComplex.Cochain P₀ S₀ 0 at β
      have hβ0 : P₀.d (-1) 0 ≫ β.v 0 0 (add_zero 0) = 0 := by
        have hβ' : CochainComplex.HomComplex.δ 0 1 β = 0 := hβ
        have hδ := CochainComplex.HomComplex.Cochain.congr_v hβ' (-1) 0 (by omega)
        rw [CochainComplex.HomComplex.δ_zero_cochain_v,
          CochainComplex.HomComplex.Cochain.zero_v] at hδ
        have hdS : S₀.d (-1) 0 = 0 :=
          (HomologicalComplex.isZero_single_obj_X _ 0 Q (-1) (by omega)).eq_of_src _ _
        rw [hdS, Limits.comp_zero, zero_sub, neg_eq_zero] at hδ
        exact hδ
      let β0 : P₀.X 0 ⟶ S₀.X 0 := β.v 0 0 (add_zero 0)
      have hwell : ∀ x y : P₀.X 0, ε₀.f 0 x = ε₀.f 0 y → β0 x = β0 y := by
        intro x y hxy
        have hdiff : ε₀.f 0 (x - y) = 0 := by simp [map_sub, hxy]
        obtain ⟨z, hz⟩ := hker (x - y) hdiff
        have hsub : β0 (x - y) = 0 := by
          rw [← hz, ← ConcreteCategory.comp_apply, hβ0]
          rfl
        exact sub_eq_zero.mp (by simpa [map_sub] using hsub)
      let gfun : ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G).X 0 → S₀.X 0 :=
        fun y => β0 (Function.surjInv hsurj_ε y)
      have hg_comp : ∀ x : P₀.X 0, gfun (ε₀.f 0 x) = β0 x := fun x =>
        hwell _ _ (Function.surjInv_eq hsurj_ε (ε₀.f 0 x))
      let glin : ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G).X 0 ⟶ S₀.X 0 :=
        ModuleCat.ofHom
          { toFun := gfun
            map_add' := fun y₁ y₂ => by
              change ↑(((CochainComplex.singleFunctor (ModuleCat A) 0).obj G).X 0) at y₁ y₂
              change gfun (y₁ + y₂) = gfun y₁ + gfun y₂
              obtain ⟨x₁, hx₁⟩ := hsurj_ε y₁
              obtain ⟨x₂, hx₂⟩ := hsurj_ε y₂
              dsimp [gfun]
              have h1 : β0 (Function.surjInv hsurj_ε (y₁ + y₂)) = β0 (x₁ + x₂) := by
                apply hwell
                rw [Function.surjInv_eq hsurj_ε, map_add, hx₁, hx₂]
              have h2 : β0 (Function.surjInv hsurj_ε y₁) = β0 x₁ := by
                apply hwell
                rw [Function.surjInv_eq hsurj_ε, hx₁]
              have h3 : β0 (Function.surjInv hsurj_ε y₂) = β0 x₂ := by
                apply hwell
                rw [Function.surjInv_eq hsurj_ε, hx₂]
              rw [h1, h2, h3, map_add]
            map_smul' := fun r y => by
              change ↑(((CochainComplex.singleFunctor (ModuleCat A) 0).obj G).X 0) at y
              change gfun (r • y) = r • gfun y
              obtain ⟨x, hx⟩ := hsurj_ε y
              dsimp [gfun]
              have h1 : β0 (Function.surjInv hsurj_ε (r • y)) = β0 (r • x) := by
                apply hwell
                rw [Function.surjInv_eq hsurj_ε, map_smul, hx]
              have h2 : β0 (Function.surjInv hsurj_ε y) = β0 x := by
                apply hwell
                rw [Function.surjInv_eq hsurj_ε, hx]
              rw [h1, h2, map_smul] }
      let γ : CochainComplex.HomComplex.Cochain ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G) S₀ 0 :=
        CochainComplex.HomComplex.Cochain.single glin 0
      let γ₁ : ↑K₁.X₂ := γ
      refine ⟨γ₁, ?_⟩
      apply (AddCommGrpCat.mono_iff_injective K₂.abCyclesIso.inv).mp inferInstance
      rw [← ConcreteCategory.comp_apply, Category.assoc, K₂.abCyclesIso.hom_inv_id,
        Category.comp_id]
      apply (AddCommGrpCat.mono_iff_injective K₂.iCycles).mp inferInstance
      rw [← ConcreteCategory.comp_apply, ShortComplex.liftCycles_i,
        ShortComplex.abCyclesIso_inv_apply_iCycles]
      change CochainComplex.HomComplex.Cochain P₀ S₀ 0 at β
      change (CochainComplex.HomComplex.Cochain.ofHom ε₀).comp γ (zero_add 0) = β
      refine CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_
      rw [CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
        CochainComplex.HomComplex.Cochain.ofHom_v]
      by_cases hq : q = 0
      · subst hq
        obtain rfl : p = 0 := by omega
        ext x
        dsimp [γ]
        rw [CochainComplex.HomComplex.Cochain.single_v]
        exact hg_comp x
      · rw [q17 _ Q _ hpq hq,
          q17 _ Q β hpq hq]
        simp
  · have h1 : (CochainComplex.HomComplex ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G) S₀).ExactAt n := by
      refine q7 _ n ?_
      rw [AddCommGrpCat.isZero_iff_subsingleton]
      refine ⟨fun γ₁ γ₂ => CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_⟩
      by_cases hq : q = 0
      · subst hq
        exact (HomologicalComplex.isZero_single_obj_X _ 0 G p (by omega)).eq_of_src _ _
      · rw [q17 _ Q γ₁ hpq hq,
          q17 _ Q γ₂ hpq hq]
    have h2 : (CochainComplex.HomComplex P₀ S₀).ExactAt n := by
      rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
      rw [ShortComplex.ab_exact_iff]
      intro γ hγ
      change CochainComplex.HomComplex.Cochain P₀ S₀ n at γ
      change CochainComplex.HomComplex.δ n (n + 1) γ = 0 at hγ
      have hT_ex : ((CochainComplex.HomComplex T S₀).sc' n (n + 1) (n + 2)).Exact := by
        have hx := hTQ (n + 1)
        rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp; omega)] at hx
        exact hx
      rw [ShortComplex.ab_exact_iff] at hT_ex
      have hq0 : (-n - 1 : ℤ) + (n + 1) = 0 := by omega
      let γT_mor : T.X (-n - 1) ⟶ S₀.X 0 :=
        eqToHom (show T.X (-n - 1) = P₀.X (-n) from (if_pos (by omega : -n ≤ 0)).symm) ≫
          γ.v (-n) 0 (by omega)
      let γT : CochainComplex.HomComplex.Cochain T S₀ (n + 1) :=
        CochainComplex.HomComplex.Cochain.single γT_mor (n + 1)
      have hγT : CochainComplex.HomComplex.δ (n + 1) (n + 2) γT = 0 := by
        refine CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_
        by_cases hq : q = 0
        · subst hq
          have hp : p = -n - 2 := by omega
          subst hp
          rw [CochainComplex.HomComplex.δ_v (n + 1) (n + 2) (by omega) γT (-n - 2) 0 (by omega)
            (-1) (-n - 1) (by omega) (by omega)]
          have hS0 : S₀.d (-1) 0 = 0 :=
            (HomologicalComplex.isZero_single_obj_X _ 0 Q (-1) (by omega)).eq_of_src _ _
          have hγT_1 : γT.v (-n - 2) (-1) (by omega) = 0 :=
            q17 _ Q γT (by omega) (by omega)
          rw [hγT_1, hS0, Limits.comp_zero, zero_add]
          have hv : γT.v (-n - 1) 0 (by omega) = γT_mor :=
            CochainComplex.HomComplex.Cochain.single_v γT_mor (n + 1) (by omega)
          rw [hv]
          have hδ := CochainComplex.HomComplex.Cochain.congr_v hγ (-n - 1) 0 (by omega)
          rw [CochainComplex.HomComplex.δ_v n (n + 1) rfl γ (-n - 1) 0 (by omega)
            (-1) (-n) rfl (by omega)] at hδ
          have hγ_1 : γ.v (-n - 1) (-1) (by omega) = 0 :=
            q17 _ Q γ (by omega) (by omega)
          rw [hγ_1, hS0, Limits.comp_zero, zero_add] at hδ
          have hP0_d : P₀.d (-n - 1) (-n) =
              eqToHom (show P₀.X (-n - 1) = T.X (-n - 1 - 1) from
                if_pos (by omega : -n - 1 ≤ 0)) ≫ T.d (-n - 1 - 1) (-n - 1) ≫
                eqToHom (show T.X (-n - 1) = P₀.X (-n) from
                  (if_pos (by omega : -n ≤ 0)).symm) := by
            dsimp [P₀, q8]
            rw [dif_pos (by omega), dif_pos (by omega)]
          have h0 : P₀.d (-n - 1) (-n) ≫ γ.v (-n) 0 (by omega) = 0 := by
            rw [CochainComplex.HomComplex.Cochain.zero_v] at hδ
            have hδ' := congrArg (fun u => (n + 1).negOnePow • u) hδ
            simpa [smul_smul, Int.units_mul_self] using hδ'
          rw [hP0_d] at h0
          simp only [Category.assoc] at h0
          have h1' : T.d (-n - 1 - 1) (-n - 1) ≫ γT_mor = 0 := by
            rw [← cancel_epi (eqToHom (show P₀.X (-n - 1) = T.X (-n - 1 - 1) from
              if_pos (by omega : -n - 1 ≤ 0))), Limits.comp_zero]
            dsimp [γT_mor]
            exact h0
          rw [CochainComplex.HomComplex.Cochain.zero_v,
            show (-n - 2 : ℤ) = -n - 1 - 1 by omega, h1', smul_zero]
        · rw [CochainComplex.HomComplex.δ_v (n + 1) (n + 2) (by omega) γT p q hpq
            (q - 1) (p + 1) rfl rfl]
          have hterm1 : γT.v p (q - 1) (by omega) ≫ S₀.d (q - 1) q = 0 := by
            by_cases hq1 : q = 1
            · subst hq1
              have hd : S₀.d (1 - 1) 1 = 0 :=
                (HomologicalComplex.isZero_single_obj_X _ 0 Q 1 (by lia)).eq_of_tgt _ _
              rw [hd, Limits.comp_zero]
            · rw [q17 _ Q γT (by lia) (by lia), Limits.zero_comp]
          have hv2 : γT.v (p + 1) q (by lia) = 0 := by
            by_cases hp1 : p + 1 = -n - 1
            · exfalso; apply hq; lia
            · exact CochainComplex.HomComplex.Cochain.single_v_eq_zero γT_mor (n + 1) (p + 1) q
                (by lia) hp1
          rw [hterm1, hv2, Limits.comp_zero, smul_zero, add_zero]
          simp
      obtain ⟨βT, hβT⟩ := hT_ex γT hγT
      change CochainComplex.HomComplex.Cochain T S₀ n at βT
      change CochainComplex.HomComplex.δ n (n + 1) βT = γT at hβT
      let β_mor : P₀.X (-(n - 1)) ⟶ S₀.X 0 :=
        eqToHom (if_pos (by omega : -(n - 1) ≤ 0)) ≫
          (((n + 1).negOnePow * n.negOnePow) • βT.v (-(n - 1) - 1) 0 (by omega))
      refine ⟨CochainComplex.HomComplex.Cochain.single β_mor (n - 1),
        CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_⟩
      change (CochainComplex.HomComplex.δ (n - 1) n
        (CochainComplex.HomComplex.Cochain.single β_mor (n - 1))).v p q hpq = γ.v p q hpq
      by_cases hq : q = 0
      · subst hq
        obtain rfl : p = -n := by omega
        rw [CochainComplex.HomComplex.δ_v (n - 1) n (by omega) _ (-n) 0 (by omega)
          (-1) (-(n - 1)) rfl (by omega)]
        have hS0 : S₀.d (-1) 0 = 0 :=
          (HomologicalComplex.isZero_single_obj_X _ 0 Q (-1) (by omega)).eq_of_src _ _
        have hβ_1 : (CochainComplex.HomComplex.Cochain.single β_mor (n - 1)).v (-n) (-1) (by omega) = 0 :=
          q17 _ Q _ (by omega) (by omega)
        rw [hβ_1, hS0, Limits.comp_zero, zero_add]
        have hvβ : (CochainComplex.HomComplex.Cochain.single β_mor (n - 1)).v (-(n - 1)) 0 (by omega) =
            β_mor :=
          CochainComplex.HomComplex.Cochain.single_v β_mor (n - 1) (by omega)
        rw [hvβ]
        have hδT := CochainComplex.HomComplex.Cochain.congr_v hβT (-n - 1) 0 (by omega)
        rw [CochainComplex.HomComplex.δ_v n (n + 1) rfl βT (-n - 1) 0 (by omega)
          (-1) (-(n - 1) - 1) rfl (by omega)] at hδT
        have hβT_1 : βT.v (-n - 1) (-1) (by omega) = 0 :=
          q17 _ Q βT (by omega) (by omega)
        rw [hβT_1, hS0, Limits.comp_zero, zero_add] at hδT
        have hvγT : γT.v (-n - 1) 0 (by omega) = γT_mor :=
          CochainComplex.HomComplex.Cochain.single_v γT_mor (n + 1) (by omega)
        rw [hvγT] at hδT
        have hP0_d : P₀.d (-n) (-(n - 1)) =
            eqToHom (if_pos (by omega : -n ≤ 0)) ≫ T.d (-n - 1) (-(n - 1) - 1) ≫
              eqToHom (if_pos (by omega : -(n - 1) ≤ 0)).symm := by
          dsimp [P₀, q8]
          rw [dif_pos (by omega), dif_pos (by omega)]
        rw [hP0_d]
        dsimp [P₀, q8, β_mor]
        simp only [Category.assoc, Linear.comp_units_smul, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        have hsign : n.negOnePow * ((n + 1).negOnePow * n.negOnePow) = (n + 1).negOnePow := by
          rw [mul_left_comm, Int.units_mul_self, mul_one]
        have hgoal : n.negOnePow • (((n + 1).negOnePow * n.negOnePow) •
            (eqToHom (if_pos (by omega : -n ≤ 0)) ≫ T.d (-n - 1) (-(n - 1) - 1) ≫
              βT.v (-(n - 1) - 1) 0 (by omega))) = γ.v (-n) 0 hpq := by
          rw [smul_smul, hsign,
            ← Linear.comp_units_smul (eqToHom (if_pos (by omega : -n ≤ 0))) (n + 1).negOnePow,
            hδT]
          dsimp [P₀, q8, γT_mor]
          simp [← Category.assoc]
        exact hgoal
      · exact q17 _ Q _ hpq hq |>.trans
          (q17 _ Q γ hpq hq).symm
    exact (quasiIsoAt_iff_exactAt _ n h1).mpr h2

private noncomputable def q19 {A : Type} [Ring A]
    (K L : CochainComplex (ModuleCat A) ℤ) (a : ℤ) :
    CochainComplex.HomComplex K (L⟦a⟧) ≅ (CochainComplex.HomComplex K L)⟦a⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n' => AddEquiv.toAddCommGrpIso
      (CochainComplex.HomComplex.Cochain.rightShiftAddEquiv K L (n' + a) a n' rfl).symm)
    (fun n' m' _ => by
      ext γ
      change CochainComplex.HomComplex.Cochain K (L⟦a⟧) n' at γ
      change a.negOnePow • CochainComplex.HomComplex.δ (n' + a) (m' + a)
          (γ.rightUnshift (n' + a) rfl) =
        CochainComplex.HomComplex.Cochain.rightUnshift
          (CochainComplex.HomComplex.δ n' m' γ) (m' + a) rfl
      rw [CochainComplex.HomComplex.Cochain.δ_rightUnshift γ (n' + a) rfl (m' + a) m' rfl,
        smul_smul, Int.units_mul_self, one_smul])

private lemma q20 {A : Type} [Ring A]
    (T : CochainComplex (ModuleCat A) ℤ) (hTex : ∀ n : ℤ, T.ExactAt n)
    {G : ModuleCat A} (eG : G ≅ T.cycles 0)
    (Q : ModuleCat A) (hTQ : ∀ n : ℤ,
      (CochainComplex.HomComplex T ((CochainComplex.singleFunctor (ModuleCat A) 0).obj Q)).ExactAt n)
    (b : ℤ) :
    QuasiIso (q0 (q13 T eG)
      ((CochainComplex.singleFunctor (ModuleCat A) b).obj Q)) := by
  let S₀ := (CochainComplex.singleFunctor (ModuleCat A) 0).obj Q
  let Sb := (CochainComplex.singleFunctor (ModuleCat A) b).obj Q
  let isoS : Sb ≅ S₀⟦-b⟧ :=
    ((CochainComplex.singleFunctors (ModuleCat A)).shiftIso (-b) b 0 (by lia)).symm.app Q
  let postIso (K : CochainComplex (ModuleCat A) ℤ) :
      CochainComplex.HomComplex K Sb ≅ CochainComplex.HomComplex K (S₀⟦-b⟧) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => AddEquiv.toAddCommGrpIso
        { toFun := fun γ => γ.comp (CochainComplex.HomComplex.Cochain.ofHom isoS.hom) (add_zero n)
          invFun := fun γ => γ.comp (CochainComplex.HomComplex.Cochain.ofHom isoS.inv) (add_zero n)
          left_inv := fun γ => by
            change CochainComplex.HomComplex.Cochain K Sb n at γ
            change (γ.comp (CochainComplex.HomComplex.Cochain.ofHom isoS.hom) (add_zero n)).comp
              (CochainComplex.HomComplex.Cochain.ofHom isoS.inv) (add_zero n) = γ
            rw [CochainComplex.HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain]
            have : (CochainComplex.HomComplex.Cochain.ofHom isoS.hom).comp
                (CochainComplex.HomComplex.Cochain.ofHom isoS.inv) (add_zero 0) =
                CochainComplex.HomComplex.Cochain.ofHom (𝟙 Sb) := by
              refine CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_
              have hpq' : p = q := by lia
              subst hpq'
              simp only [CochainComplex.HomComplex.Cochain.comp_zero_cochain_v,
                CochainComplex.HomComplex.Cochain.ofHom_v]
              rw [← HomologicalComplex.comp_f, isoS.hom_inv_id]
            rw [this]
            refine CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_
            simp only [CochainComplex.HomComplex.Cochain.comp_zero_cochain_v,
              CochainComplex.HomComplex.Cochain.ofHom_v, HomologicalComplex.id_f, Category.comp_id]
          right_inv := fun γ => by
            change CochainComplex.HomComplex.Cochain K (S₀⟦-b⟧) n at γ
            change (γ.comp (CochainComplex.HomComplex.Cochain.ofHom isoS.inv) (add_zero n)).comp
              (CochainComplex.HomComplex.Cochain.ofHom isoS.hom) (add_zero n) = γ
            rw [CochainComplex.HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain]
            have : (CochainComplex.HomComplex.Cochain.ofHom isoS.inv).comp
                (CochainComplex.HomComplex.Cochain.ofHom isoS.hom) (add_zero 0) =
                CochainComplex.HomComplex.Cochain.ofHom (𝟙 (S₀⟦-b⟧)) := by
              refine CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_
              have hpq' : p = q := by lia
              subst hpq'
              simp only [CochainComplex.HomComplex.Cochain.comp_zero_cochain_v,
                CochainComplex.HomComplex.Cochain.ofHom_v]
              rw [← HomologicalComplex.comp_f, isoS.inv_hom_id]
            rw [this]
            refine CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_
            simp only [CochainComplex.HomComplex.Cochain.comp_zero_cochain_v,
              CochainComplex.HomComplex.Cochain.ofHom_v, HomologicalComplex.id_f, Category.comp_id]
          map_add' := fun γ₁ γ₂ => CochainComplex.HomComplex.Cochain.add_comp _ _ _ (add_zero n) })
      (fun n m _ => by
        ext γ
        exact CochainComplex.HomComplex.δ_comp_ofHom γ isoS.hom m)
  have hq0 : QuasiIso (q0 (q13 T eG) S₀) :=
    q18 T hTex eG Q hTQ
  have hqshift : QuasiIso ((q0 (q13 T eG) S₀)⟦-b⟧') := by
    let := HasDerivedCategory.standard AddCommGrpCat
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso] at hq0 ⊢
    have hcomm := ((DerivedCategory.Q (C := AddCommGrpCat)).commShiftIso (-b)).hom.naturality
      (q0 (q13 T eG) S₀)
    have : IsIso (((DerivedCategory.Q (C := AddCommGrpCat)).commShiftIso (-b)).hom.app
        (((CochainComplex.singleFunctor (ModuleCat A) 0).obj G).HomComplex S₀) ≫
        (DerivedCategory.Q.map (q0 (q13 T eG) S₀))⟦-b⟧') :=
      inferInstance
    have : IsIso (DerivedCategory.Q.map ((q0 (q13 T eG) S₀)⟦-b⟧') ≫
        ((DerivedCategory.Q (C := AddCommGrpCat)).commShiftIso (-b)).hom.app
          ((q8 T).HomComplex S₀)) := by
      change IsIso ((shiftFunctor (CochainComplex AddCommGrpCat ℤ) (-b) ⋙
          (DerivedCategory.Q (C := AddCommGrpCat))).map
        (q0 (q13 T eG) S₀) ≫
        ((DerivedCategory.Q (C := AddCommGrpCat)).commShiftIso (-b)).hom.app
          ((q8 T).HomComplex S₀))
      rw [hcomm]
      change IsIso (((DerivedCategory.Q (C := AddCommGrpCat)).commShiftIso (-b)).hom.app
          (((CochainComplex.singleFunctor (ModuleCat A) 0).obj G).HomComplex S₀) ≫
          (DerivedCategory.Q.map (q0 (q13 T eG) S₀))⟦-b⟧')
      infer_instance
    exact IsIso.of_isIso_comp_right _
      (((DerivedCategory.Q (C := AddCommGrpCat)).commShiftIso (-b)).hom.app
        ((q8 T).HomComplex S₀))
  have hnat : q0 (q13 T eG) Sb ≫
      (postIso _).hom ≫ (q19 _ S₀ (-b)).hom =
      (postIso _).hom ≫ (q19 _ S₀ (-b)).hom ≫
        (q0 (q13 T eG) S₀)⟦-b⟧' := by
    ext n' γ
    change CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G) Sb n' at γ
    change CochainComplex.HomComplex.Cochain.rightUnshift
      (((CochainComplex.HomComplex.Cochain.ofHom (q13 T eG)).comp
        γ (zero_add n')).comp (CochainComplex.HomComplex.Cochain.ofHom isoS.hom) (add_zero n'))
      (n' + -b) rfl =
      (CochainComplex.HomComplex.Cochain.ofHom (q13 T eG)).comp
        (CochainComplex.HomComplex.Cochain.rightUnshift
          (γ.comp (CochainComplex.HomComplex.Cochain.ofHom isoS.hom) (add_zero n'))
          (n' + -b) rfl) (zero_add (n' + -b))
    refine CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_
    rw [CochainComplex.HomComplex.Cochain.rightUnshift_v _ (n' + -b) rfl p q hpq (p + n') rfl,
      CochainComplex.HomComplex.Cochain.comp_zero_cochain_v,
      CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
      CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
      CochainComplex.HomComplex.Cochain.rightUnshift_v _ (n' + -b) rfl p q hpq (p + n') rfl,
      CochainComplex.HomComplex.Cochain.comp_zero_cochain_v]
    simp only [Category.assoc]
  have hcomp_q : QuasiIso (q0 (q13 T eG) Sb ≫
      (postIso _).hom ≫ (q19 _ S₀ (-b)).hom) := by
    rw [hnat]
    infer_instance
  let := HasDerivedCategory.standard AddCommGrpCat
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso] at hcomp_q ⊢
  rw [DerivedCategory.Q.map_comp] at hcomp_q
  exact IsIso.of_isIso_comp_right _
    (DerivedCategory.Q.map ((postIso _).hom ≫ (q19 _ S₀ (-b)).hom))

private noncomputable def q21 {A : Type} [Ring A]
    (X : CochainComplex (ModuleCat A) ℤ) (b : ℤ) [X.IsStrictlyLE b] :
    CochainComplex (ModuleCat A) ℤ where
  X i := if i = b then 0 else X.X i
  d i j :=
    if hi : i = b then 0
    else if hj : j = b then 0
    else eqToHom (if_neg hi) ≫ X.d i j ≫ eqToHom (if_neg hj).symm
  shape i j hij := by
    by_cases hi : i = b
    · simp [hi]
    · by_cases hj : j = b
      · simp [hi, hj]
      · simp [hi, hj]
        rw [X.shape i j hij]
  d_comp_d' i j l hij hjl := by
    by_cases hi : i = b
    · simp [hi]
    · by_cases hj : j = b
      · simp [hi, hj]
      · by_cases hl : l = b
        · simp [hi, hj, hl]
        · simp [hi, hj, hl]

private noncomputable def q22 {A : Type} [Ring A]
    (K : CochainComplex (ModuleCat A) ℤ) {L₁ L₂ : CochainComplex (ModuleCat A) ℤ}
    (g : L₁ ⟶ L₂) :
    CochainComplex.HomComplex K L₁ ⟶ CochainComplex.HomComplex K L₂ where
  f n := AddCommGrpCat.ofHom
    { toFun := fun γ => γ.comp (CochainComplex.HomComplex.Cochain.ofHom g) (add_zero n)
      map_add' := fun γ₁ γ₂ => CochainComplex.HomComplex.Cochain.add_comp _ _ _ (add_zero n)
      map_zero' := CochainComplex.HomComplex.Cochain.zero_comp _ (add_zero n) }
  comm' n m _ := by
    ext γ
    exact CochainComplex.HomComplex.δ_comp_ofHom γ g m

private lemma q23 {A : Type} [Ring A]
    {P K L₁ L₂ : CochainComplex (ModuleCat A) ℤ} (f : P ⟶ K) (g : L₁ ⟶ L₂) :
    q0 f L₁ ≫ q22 P g = q22 K g ≫ q0 f L₂ := by
  ext n γ
  exact CochainComplex.HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain
    (CochainComplex.HomComplex.Cochain.ofHom f) γ
    (CochainComplex.HomComplex.Cochain.ofHom g) (add_zero n)

private lemma q24 {A : Type} [Ring A]
    (K : CochainComplex (ModuleCat A) ℤ) {L₁ L₂ L₃ : CochainComplex (ModuleCat A) ℤ}
    (g₁ : L₁ ⟶ L₂) (g₂ : L₂ ⟶ L₃) :
    q22 K (g₁ ≫ g₂) = q22 K g₁ ≫ q22 K g₂ := by
  ext n γ
  change CochainComplex.HomComplex.Cochain K L₁ n at γ
  change γ.comp (CochainComplex.HomComplex.Cochain.ofHom (g₁ ≫ g₂)) (add_zero n) =
    (γ.comp (CochainComplex.HomComplex.Cochain.ofHom g₁) (add_zero n)).comp
      (CochainComplex.HomComplex.Cochain.ofHom g₂) (add_zero n)
  have hof : CochainComplex.HomComplex.Cochain.ofHom (g₁ ≫ g₂) =
      (CochainComplex.HomComplex.Cochain.ofHom g₁).comp
        (CochainComplex.HomComplex.Cochain.ofHom g₂) (add_zero 0) := by
    ext p; simp
  rw [hof, ← CochainComplex.HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain]

private lemma q25 {A : Type} [Ring A]
    (K : CochainComplex (ModuleCat A) ℤ) {L₁ L₂ : CochainComplex (ModuleCat A) ℤ} :
    q22 K (0 : L₁ ⟶ L₂) = 0 := by
  ext n γ
  change CochainComplex.HomComplex.Cochain K L₁ n at γ
  change γ.comp (CochainComplex.HomComplex.Cochain.ofHom (0 : L₁ ⟶ L₂)) (add_zero n) = 0
  simp [CochainComplex.HomComplex.Cochain.ofHom_zero]

private lemma q26 {A : Type} [Ring A]
    (T : CochainComplex (ModuleCat A) ℤ) (hTex : ∀ n : ℤ, T.ExactAt n)
    {G : ModuleCat A} (eG : G ≅ T.cycles 0)
    (hTQ : ∀ (Q : ModuleCat A), Projective Q → ∀ n : ℤ,
      (CochainComplex.HomComplex T ((CochainComplex.singleFunctor (ModuleCat A) 0).obj Q)).ExactAt n) :
    ∀ (k : ℕ) (a b : ℤ) (X : CochainComplex (ModuleCat A) ℤ),
      X.IsStrictlyGE a → X.IsStrictlyLE b → (∀ n : ℤ, Projective (X.X n)) →
      b - a < (k : ℤ) →
      QuasiIso (q0 (q13 T eG) X) := by
  intro k
  induction k with
  | zero =>
    intro a b X hGE hLE _ hba
    have hlt : b < a := by lia
    have hXzero : ∀ i : ℤ, IsZero (X.X i) := fun i => by
      by_cases hi : i < a
      · exact X.isZero_of_isStrictlyGE a i hi
      · exact X.isZero_of_isStrictlyLE b i (by lia)
    have h1 : ∀ K : CochainComplex (ModuleCat A) ℤ,
        IsZero (CochainComplex.HomComplex K X) := fun K => by
      rw [IsZero.iff_id_eq_zero]
      ext n γ
      change CochainComplex.HomComplex.Cochain K X n at γ
      change γ = 0
      exact CochainComplex.HomComplex.Cochain.ext _ _ fun p q _ =>
        (hXzero q).eq_of_tgt _ _
    let := HasDerivedCategory.standard AddCommGrpCat
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    have hQ1 : IsZero (DerivedCategory.Q.obj
        (CochainComplex.HomComplex ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G) X)) := by
      rw [IsZero.iff_id_eq_zero, ← DerivedCategory.Q.map_id,
        (IsZero.iff_id_eq_zero _).mp (h1 _), Functor.map_zero]
    have hQ2 : IsZero (DerivedCategory.Q.obj (CochainComplex.HomComplex (q8 T) X)) := by
      rw [IsZero.iff_id_eq_zero, ← DerivedCategory.Q.map_id,
        (IsZero.iff_id_eq_zero _).mp (h1 _), Functor.map_zero]
    exact ⟨⟨0, hQ1.eq_of_src _ _, hQ2.eq_of_src _ _⟩⟩
  | succ k ih =>
    intro a b X hGE hLE hProj hba
    by_cases hlt : b < a
    · exact ih a b X hGE hLE hProj (by lia)
    have hab : a ≤ b := by lia
    let X' := q21 X b
    have hX'_GE : X'.IsStrictlyGE a := by
      rw [CochainComplex.isStrictlyGE_iff]
      intro i hi
      dsimp [X', q21]
      split_ifs
      · exact isZero_zero _
      · exact X.isZero_of_isStrictlyGE a i hi
    have hX'_LE : X'.IsStrictlyLE (b - 1) := by
      rw [CochainComplex.isStrictlyLE_iff]
      intro i hi
      dsimp [X', q21]
      split_ifs with h
      · exact isZero_zero _
      · exact X.isZero_of_isStrictlyLE b i (by lia)
    have hX'_Proj : ∀ n : ℤ, Projective (X'.X n) := fun n => by
      dsimp [X', q21]
      split_ifs
      · exact ⟨fun f e _ => ⟨0, (isZero_zero _).eq_of_src _ _⟩⟩
      · exact hProj n
    let Sb := (HomologicalComplex.single (ModuleCat A) (ComplexShape.up ℤ) b).obj (X.X b)
    have hq_top : QuasiIso (q0 (q13 T eG) Sb) :=
      q20 T hTex eG (X.X b) (hTQ (X.X b) (hProj b)) b
    have hq_rest : QuasiIso (q0 (q13 T eG) X') :=
      ih a (b - 1) X' hX'_GE hX'_LE hX'_Proj (by lia)
    let ι : Sb ⟶ X :=
      HomologicalComplex.mkHomFromSingle (𝟙 (X.X b)) (fun j hj => by
        change b + 1 = j at hj
        exact (X.isZero_of_isStrictlyLE b j (by lia)).eq_of_tgt _ _)
    let π : X ⟶ X' :=
      { f := fun i =>
          if hi : i = b then 0
          else eqToHom (if_neg hi).symm
        comm' := fun i j hij => by
          by_cases hi : i = b
          · subst hi
            have hj : j = i + 1 := by change i + 1 = j at hij; exact hij.symm
            have hjb : j ≠ i := by lia
            have hz : IsZero (X'.X j) := by
              dsimp [X', q21]
              rw [if_neg hjb]
              exact X.isZero_of_isStrictlyLE i j (by lia)
            exact hz.eq_of_tgt _ _
          · by_cases hj : j = b
            · subst hj
              have hz : IsZero (X'.X j) := by
                dsimp [X', q21]
                rw [if_pos rfl]
                exact isZero_zero _
              exact hz.eq_of_tgt _ _
            · dsimp [X', q21]
              simp [hi, hj] }
    have hιπ : ι ≫ π = 0 := by
      refine HomologicalComplex.Hom.ext (funext fun i => ?_)
      change ι.f i ≫ π.f i = 0
      by_cases hi : i = b
      · subst hi
        simp [π]
      · exact (HomologicalComplex.isZero_single_obj_X _ b (X.X b) i hi).eq_of_src _ _
    let S (K : CochainComplex (ModuleCat A) ℤ) :
        ShortComplex (CochainComplex AddCommGrpCat ℤ) :=
      ShortComplex.mk (q22 K ι) (q22 K π)
        (by rw [← q24, hιπ, q25])
    have hS : ∀ K : CochainComplex (ModuleCat A) ℤ, (S K).ShortExact := fun K => by
      rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
      intro n
      refine
        { exact := ?_
          mono_f := ?_
          epi_g := ?_ }
      · rw [ShortComplex.ab_exact_iff]
        intro γ hγ
        change CochainComplex.HomComplex.Cochain K X n at γ
        let γ₁ : CochainComplex.HomComplex.Cochain K Sb n :=
          CochainComplex.HomComplex.Cochain.mk fun p q hpq =>
            if hq : q = b then
              γ.v p q hpq ≫ eqToHom (by subst hq; rfl) ≫
                (HomologicalComplex.singleObjXSelf _ b (X.X b)).inv ≫
                eqToHom (by subst hq; rfl)
            else 0
        refine ⟨γ₁, CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_⟩
        change (γ₁.comp (CochainComplex.HomComplex.Cochain.ofHom ι) (add_zero n)).v p q hpq =
          γ.v p q hpq
        rw [CochainComplex.HomComplex.Cochain.comp_zero_cochain_v,
          CochainComplex.HomComplex.Cochain.ofHom_v]
        by_cases hq : q = b
        · subst hq
          dsimp [γ₁]
          simp [ι]
        · dsimp [γ₁]
          rw [dif_neg hq, Limits.zero_comp]
          have hγq := CochainComplex.HomComplex.Cochain.congr_v hγ p q hpq
          change (γ.comp (CochainComplex.HomComplex.Cochain.ofHom π) (add_zero n)).v p q hpq =
            (0 : CochainComplex.HomComplex.Cochain K X' n).v p q hpq at hγq
          rw [CochainComplex.HomComplex.Cochain.comp_zero_cochain_v,
            CochainComplex.HomComplex.Cochain.ofHom_v,
            CochainComplex.HomComplex.Cochain.zero_v] at hγq
          dsimp [π] at hγq
          rw [dif_neg hq] at hγq
          have h0 : γ.v p q hpq ≫ eqToHom (if_neg hq).symm = 0 := hγq
          have := congrArg (fun u => u ≫ eqToHom (if_neg hq)) h0
          simpa [Category.assoc] using this.symm
      · rw [AddCommGrpCat.mono_iff_injective]
        intro γ₁ γ₂ hγ
        change CochainComplex.HomComplex.Cochain K Sb n at γ₁ γ₂
        refine CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_
        by_cases hq : q = b
        · subst hq
          have hv := CochainComplex.HomComplex.Cochain.congr_v hγ p q hpq
          change (γ₁.comp (CochainComplex.HomComplex.Cochain.ofHom ι) (add_zero n)).v p q hpq =
            (γ₂.comp (CochainComplex.HomComplex.Cochain.ofHom ι) (add_zero n)).v p q hpq at hv
          rw [CochainComplex.HomComplex.Cochain.comp_zero_cochain_v,
            CochainComplex.HomComplex.Cochain.comp_zero_cochain_v,
            CochainComplex.HomComplex.Cochain.ofHom_v] at hv
          dsimp [Sb] at γ₁ γ₂ hv
          dsimp [ι] at hv
          rw [HomologicalComplex.mkHomFromSingle_f, Category.comp_id,
            Iso.cancel_iso_hom_right] at hv
          exact hv
        · exact (HomologicalComplex.isZero_single_obj_X _ b (X.X b) q hq).eq_of_tgt _ _
      · rw [AddCommGrpCat.epi_iff_surjective]
        intro γ'
        change CochainComplex.HomComplex.Cochain K X' n at γ'
        let γ : CochainComplex.HomComplex.Cochain K X n :=
          CochainComplex.HomComplex.Cochain.mk fun p q hpq =>
            if hq : q = b then 0 else γ'.v p q hpq ≫ eqToHom (if_neg hq)
        refine ⟨γ, CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_⟩
        change (γ.comp (CochainComplex.HomComplex.Cochain.ofHom π) (add_zero n)).v p q hpq =
          γ'.v p q hpq
        rw [CochainComplex.HomComplex.Cochain.comp_zero_cochain_v,
          CochainComplex.HomComplex.Cochain.ofHom_v]
        by_cases hq : q = b
        · subst hq
          dsimp [γ, π]
          rw [dif_pos rfl, dif_pos rfl, Limits.zero_comp]
          have hz : IsZero (X'.X q) := by
            dsimp [X', q21]
            rw [if_pos rfl]
            exact isZero_zero _
          exact hz.eq_of_tgt _ _
        · dsimp [γ, π]
          rw [dif_neg hq, dif_neg hq, Category.assoc]
          dsimp [X', q21] at γ' ⊢
          simp
    let := HasDerivedCategory.standard AddCommGrpCat
    let φS : S ((CochainComplex.singleFunctor (ModuleCat A) 0).obj G) ⟶
        S (q8 T) :=
      { τ₁ := q0 (q13 T eG) Sb
        τ₂ := q0 (q13 T eG) X
        τ₃ := q0 (q13 T eG) X'
        comm₁₂ := q23 (q13 T eG) ι
        comm₂₃ := q23 (q13 T eG) π }
    let φTri : DerivedCategory.triangleOfSES (hS _) ⟶ DerivedCategory.triangleOfSES (hS _) :=
      { hom₁ := DerivedCategory.Q.map φS.τ₁
        hom₂ := DerivedCategory.Q.map φS.τ₂
        hom₃ := DerivedCategory.Q.map φS.τ₃
        comm₁ := by
          change DerivedCategory.Q.map (S _).f ≫ DerivedCategory.Q.map φS.τ₂ =
            DerivedCategory.Q.map φS.τ₁ ≫ DerivedCategory.Q.map (S _).f
          simp only [← DerivedCategory.Q.map_comp, φS.comm₁₂]
        comm₂ := by
          change DerivedCategory.Q.map (S _).g ≫ DerivedCategory.Q.map φS.τ₃ =
            DerivedCategory.Q.map φS.τ₂ ≫ DerivedCategory.Q.map (S _).g
          simp only [← DerivedCategory.Q.map_comp, φS.comm₂₃]
        comm₃ := DerivedCategory.triangleOfSESδ_naturality (hS _) (hS _) φS }
    have hiso1 : IsIso φTri.hom₁ := by
      change IsIso (DerivedCategory.Q.map (q0 (q13 T eG) Sb))
      rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
      exact hq_top
    have hiso3 : IsIso φTri.hom₃ := by
      change IsIso (DerivedCategory.Q.map (q0 (q13 T eG) X'))
      rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
      exact hq_rest
    have hiso2 : IsIso φTri.hom₂ :=
      Pretriangulated.isIso₂_of_isIso₁₃ φTri
        (DerivedCategory.triangleOfSES_distinguished (hS _))
        (DerivedCategory.triangleOfSES_distinguished (hS _))
        hiso1 hiso3
    change IsIso (DerivedCategory.Q.map (q0 (q13 T eG) X)) at hiso2
    rwa [DerivedCategory.isIso_Q_map_iff_quasiIso] at hiso2

end OMA

open OMA OMA.S_mo_382728 CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_382728.main := by
  intro k _ A B _ _ _ _ _ _ G hG P ε hPLE hPProj hε X hX _
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, q5]
  obtain ⟨T, hTProj, hTEx, ⟨eG⟩, hTQ⟩ := hG
  obtain ⟨⟨a, b, hGE, hLE⟩, hXProj⟩ := hX
  have : P.IsStrictlyLE 0 := hPLE
  have : (q8 T).IsStrictlyLE 0 := q9 T
  have hP0Proj : ∀ n : ℤ, Projective ((q8 T).X n) :=
    q10 T hTProj
  have hε0 : QuasiIso (q13 T eG) :=
    q16 T hTEx eG
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b - a < (k : ℤ) :=
    ⟨(b - a).toNat + 1, by lia⟩
  have hq0 : QuasiIso (q0 (q13 T eG) X.complex) :=
    q26 T hTEx eG hTQ k a b X.complex hGE hLE hXProj hk
  exact q6 ε (q13 T eG)
    X.complex hq0
