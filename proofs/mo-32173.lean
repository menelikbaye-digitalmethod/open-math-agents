import OMAStatements.S_mo_32173
import Mathlib

universe u

namespace OMA.Mo32173Disproof

open CategoryTheory CategoryTheory.Limits Opposite

private abbrev CountableMod : ObjectProperty (ModuleCat.{0} ℤ) :=
  fun X => Countable X

private instance : CountableMod.ContainsZero where
  exists_zero := ⟨ModuleCat.of ℤ PUnit, by
    refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
    · ext x
      have hx : x = 0 := Subsingleton.elim x 0
      simp [hx]
    · ext, inferInstance⟩

private instance : CountableMod.IsClosedUnderSubobjects where
  prop_of_mono f _ hY :=
    have : Countable _ := hY
    ((ModuleCat.mono_iff_injective f).mp inferInstance).countable

private instance : CountableMod.IsClosedUnderQuotients where
  prop_of_epi f _ hX :=
    have : Countable _ := hX
    ((ModuleCat.epi_iff_surjective f).mp inferInstance).countable

private instance : CountableMod.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
    rintro _ ⟨F, hF⟩
    have : ∀ j : J, Countable (F.obj ⟨j⟩) := fun j => hF ⟨j⟩
    let e := HasLimit.isoOfNatIso Discrete.natIsoFunctor ≪≫
      ModuleCat.piIsoPi (fun j : J => F.obj ⟨j⟩)
    exact CountableMod.prop_of_iso e.symm (inferInstance : Countable (∀ j : J, F.obj ⟨j⟩))

private abbrev CMod : Type 1 := CountableMod.FullSubcategory

private lemma countable_quotient (M : Submodule ℤ (ℕ →₀ ℤ)) :
    Countable ((ℕ →₀ ℤ) ⧸ M) :=
  (Submodule.Quotient.mk_surjective M).countable

private lemma essentiallySmall_cmod : EssentiallySmall.{0} CMod := by
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  let rep : Submodule ℤ (ℕ →₀ ℤ) → Skeleton CMod :=
    fun M => toSkeleton ⟨ModuleCat.of ℤ ((ℕ →₀ ℤ) ⧸ M), countable_quotient M⟩
  refine small_of_surjective (f := rep) ?_
  intro s
  obtain ⟨X, rfl⟩ := Quotient.exists_rep (s := isIsomorphicSetoid CMod) s
  have : Countable X.obj := X.property
  have : Nonempty X.obj := ⟨0⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat X.obj
  let φ : (ℕ →₀ ℤ) →ₗ[ℤ] X.obj := Finsupp.linearCombination ℤ g
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨n, rfl⟩ := hg x
    refine ⟨Finsupp.single n 1, ?_⟩
    simp only [φ, Finsupp.linearCombination_single]
    exact @one_smul ℤ _ _ X.obj.isModule.toMulAction (g n)
  let eMod : ModuleCat.of ℤ ((ℕ →₀ ℤ) ⧸ LinearMap.ker φ) ≅ X.obj :=
    (LinearMap.quotKerEquivOfSurjective φ hφ).toModuleIso
  let e : (⟨ModuleCat.of ℤ ((ℕ →₀ ℤ) ⧸ LinearMap.ker φ), countable_quotient (LinearMap.ker φ)⟩ :
      CMod) ≅ X :=
    CountableMod.isoMk eMod
  exact ⟨LinearMap.ker φ, Quotient.sound (s := isIsomorphicSetoid CMod) ⟨e⟩⟩

private local instance : EssentiallySmall.{0} CMod := essentiallySmall_cmod

private abbrev C₀ : Type 0 := SmallModel.{0} CMod

private noncomputable local instance : Preadditive C₀ :=
  Preadditive.ofFullyFaithful (equivSmallModel.{0} CMod).fullyFaithfulInverse

private noncomputable local instance : HasFiniteProducts C₀ := by
  have : ∀ (J : Type) [Finite J], HasLimitsOfShape (Discrete J) C₀ := fun J _ =>
    Adjunction.hasLimitsOfShape_of_equivalence (equivSmallModel.{0} CMod).inverse
  exact ⟨fun _ => inferInstance⟩

private noncomputable local instance : Abelian C₀ :=
  abelianOfEquivalence (equivSmallModel.{0} CMod).inverse

private abbrev C : Type u := AsSmall.{u} C₀

private abbrev A : Type u := Cᵒᵖ

private noncomputable def equivC : CMod ≌ C :=
  (equivSmallModel.{0} CMod).trans AsSmall.equiv

private noncomputable abbrev FObj : CMod := ⟨ModuleCat.of ℤ (ℕ →₀ ℤ), inferInstance⟩
private abbrev ZObj : CMod := ⟨ModuleCat.of ℤ ℤ, inferInstance⟩
private abbrev ZeroObj : CMod := ⟨ModuleCat.of ℤ PUnit, inferInstance⟩

private lemma isZero_zeroObj : IsZero ZeroObj := by
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
  · apply CountableMod.hom_ext
    ext x
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  · apply CountableMod.hom_ext
    ext

private noncomputable def shiftMap (d : ℕ) : FObj ⟶ FObj :=
  CountableMod.homMk (ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (· + d)))

private lemma shiftMap_zero : shiftMap 0 = 𝟙 FObj := by
  apply CountableMod.hom_ext
  ext x
  simp [shiftMap]

private lemma shiftMap_add (d₁ d₂ : ℕ) : shiftMap d₁ ≫ shiftMap d₂ = shiftMap (d₁ + d₂) := by
  apply CountableMod.hom_ext
  ext j
  simp [shiftMap, add_assoc]

private noncomputable def diagD : (ULift.{u} ℕ)ᵒᵖ ⥤ CMod where
  obj _ := FObj
  map {m n} _ := shiftMap (m.unop.down - n.unop.down)
  map_id _ := by simp [shiftMap_zero]
  map_comp {m n k} f g := by
    have hmn : n.unop ≤ m.unop := leOfHom f.unop
    have hnk : k.unop ≤ n.unop := leOfHom g.unop
    have hmn' : n.unop.down ≤ m.unop.down := hmn
    have hnk' : k.unop.down ≤ n.unop.down := hnk
    have hsub : (m.unop.down - n.unop.down) + (n.unop.down - k.unop.down) =
        m.unop.down - k.unop.down := by omega
    rw [shiftMap_add, hsub]

private noncomputable def zeroCone : Cone (diagD.{u}) where
  pt := ZeroObj
  π :=
    { app := fun _ => 0
      naturality := fun _ _ _ => by simp }

private noncomputable def isLimitZeroCone : IsLimit (zeroCone.{u}) where
  lift _ := 0
  fac s m := by
    simp only [zeroCone]
    symm
    apply CountableMod.hom_ext
    ext t
    let fm : s.pt.obj ⟶ ModuleCat.of ℤ (ℕ →₀ ℤ) := (s.π.app m).hom
    change fm t = 0
    apply Finsupp.ext
    intro k
    let n : (ULift.{u} ℕ)ᵒᵖ := op ⟨m.unop.down + k + 1⟩
    have hle : m.unop.down ≤ n.unop.down := by dsimp [n]; omega
    have hhom : n ⟶ m := (homOfLE (show m.unop ≤ n.unop from hle)).op
    have hw := s.w hhom
    have hval := congr_arg (fun (φ : s.pt ⟶ FObj) => (φ.hom t) k) hw
    dsimp [diagD, shiftMap] at hval
    have hdiff : n.unop.down - m.unop.down = k + 1 := by dsimp [n]; omega
    rw [hdiff] at hval
    change (fm t) k = 0
    rw [← hval]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, hj⟩
    dsimp at hj
    omega
  uniq _ m _ := isZero_zeroObj.eq_of_tgt m 0

private noncomputable def sumHom : FObj ⟶ ZObj :=
  CountableMod.homMk (ModuleCat.ofHom (Finsupp.linearCombination ℤ (fun _ : ℕ => (1 : ℤ))))

private lemma shiftMap_comp_sumHom (d : ℕ) : shiftMap d ≫ sumHom = sumHom := by
  apply CountableMod.hom_ext
  ext j
  simp [shiftMap, sumHom]

private lemma epi_sumHom : Epi sumHom := by
  have hsurj : Function.Surjective (CountableMod.ι.map sumHom) := by
    intro z
    refine ⟨Finsupp.single 0 z, ?_⟩
    simp [sumHom]
  have : Epi (CountableMod.ι.map sumHom) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact CountableMod.ι.epi_of_epi_map inferInstance

private lemma disproof_aux :
    ¬ (∀ (A : Type u) [SmallCategory A] [Abelian A],
      ∃ (R : Type u) (_ : Ring R) (V : Functor A (ModuleCat.{u} R)),
        V.Full ∧ V.Faithful ∧
        PreservesFiniteLimits V ∧
        PreservesFiniteColimits V ∧
        (∀ J : Type u, PreservesLimitsOfShape (Discrete J) V) ∧
        (∀ (J : Type u) [SmallCategory J] [IsFiltered J],
          PreservesColimitsOfShape J V)) := by
  intro hmain
  obtain ⟨R, _, V, _, hFaith, hFinLim, _, _, hFilt⟩ := hmain (A.{u})
  have : V.Faithful := hFaith
  have : PreservesFiniteLimits V := hFinLim
  have : PreservesColimitsOfShape (ULift.{u} ℕ) V := hFilt (ULift.{u} ℕ)
  have : V.PreservesMonomorphisms := inferInstance
  let D_C : (ULift.{u} ℕ)ᵒᵖ ⥤ C.{u} := diagD.{u} ⋙ equivC.{u}.functor
  let c_C : Cone D_C := equivC.{u}.functor.mapCone zeroCone.{u}
  have hc_C : IsLimit c_C := isLimitOfPreserves equivC.{u}.functor isLimitZeroCone.{u}
  let D_A : ULift.{u} ℕ ⥤ A.{u} := D_C.rightOp
  let cc_A : Cocone D_A := coconeRightOpOfCone c_C
  have hcc_A : IsColimit cc_A := isColimitCoconeRightOpOfCone D_C hc_C
  let cc_V : Cocone (D_A ⋙ V) := V.mapCocone cc_A
  have hcc_V : IsColimit cc_V := isColimitOfPreserves V hcc_A
  have hzero_C : IsZero (equivC.{u}.functor.obj ZeroObj) :=
    equivC.{u}.functor.map_isZero isZero_zeroObj
  have hzero_A : IsZero cc_A.pt := hzero_C.op
  have hzero_V : IsZero cc_V.pt := V.map_isZero hzero_A
  have hsub_V : Subsingleton cc_V.pt := by
    refine ⟨fun a b => ?_⟩
    have h1 : (𝟙 cc_V.pt : cc_V.pt ⟶ cc_V.pt) = 0 := hzero_V.eq_of_src _ _
    have ha : (𝟙 cc_V.pt : cc_V.pt ⟶ cc_V.pt) a = (0 : cc_V.pt ⟶ cc_V.pt) a :=
      congr_arg (fun f => f a) h1
    have hb : (𝟙 cc_V.pt : cc_V.pt ⟶ cc_V.pt) b = (0 : cc_V.pt ⟶ cc_V.pt) b :=
      congr_arg (fun f => f b) h1
    simpa using ha.trans hb.symm
  let Z_A : A.{u} := op (equivC.{u}.functor.obj ZObj)
  let q : ∀ n : ULift.{u} ℕ, Z_A ⟶ D_A.obj n :=
    fun _ => (equivC.{u}.functor.map sumHom).op
  have hq_nat : ∀ {m n : ULift.{u} ℕ} (f : m ⟶ n), q m ≫ D_A.map f = q n := by
    intro m n f
    dsimp [q, D_A, D_C, diagD]
    rw [← op_comp, ← Functor.map_comp, shiftMap_comp_sumHom]
  have hq_mono : ∀ n : ULift.{u} ℕ, Mono (q n) := by
    intro n
    have : Epi sumHom := epi_sumHom
    have : Epi (equivC.{u}.functor.map sumHom) := inferInstance
    exact op_mono_of_epi _
  have hVq_inj : ∀ n : ULift.{u} ℕ, Function.Injective (V.map (q n)) := by
    intro n
    have : Mono (q n) := hq_mono n
    exact (ModuleCat.mono_iff_injective (V.map (q n))).mp inferInstance
  have : PreservesColimitsOfShape (ULift.{u} ℕ) (forget (ModuleCat.{u} R)) := inferInstance
  let cc_T : Cocone ((D_A ⋙ V) ⋙ forget (ModuleCat.{u} R)) :=
    (forget (ModuleCat.{u} R)).mapCocone cc_V
  have hcc_T : IsColimit cc_T := isColimitOfPreserves (forget (ModuleCat.{u} R)) hcc_V
  have hVZ_zero : ∀ x : V.obj Z_A, x = 0 := by
    intro x
    let i0 : ULift.{u} ℕ := ⟨0⟩
    have heq : cc_T.ι.app i0 (V.map (q i0) x) = cc_T.ι.app i0 0 :=
      @Subsingleton.elim cc_V.pt hsub_V _ _
    obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcc_T
      (V.map (q i0) x) 0).mp heq
    have hcomp : V.map (q k) x = 0 := by
      have h1 : ((D_A ⋙ V) ⋙ forget (ModuleCat.{u} R)).map f (V.map (q i0) x) =
          V.map (q k) x := by
        change V.map (D_A.map f) (V.map (q i0) x) = V.map (q k) x
        rw [← ModuleCat.comp_apply, ← V.map_comp, hq_nat f]
      have h2 : ((D_A ⋙ V) ⋙ forget (ModuleCat.{u} R)).map f 0 = 0 := by
        change V.map (D_A.map f) 0 = 0
        exact map_zero _
      rw [← h1, hf, h2]
    exact hVq_inj k (hcomp.trans (map_zero _).symm)
  have hVid : V.map (𝟙 Z_A) = V.map (0 : Z_A ⟶ Z_A) := by
    ext x
    simp [hVZ_zero x]
  have hid_A : (𝟙 Z_A : Z_A ⟶ Z_A) = 0 := V.map_injective hVid
  have hid_C : (𝟙 (equivC.{u}.functor.obj ZObj)) = 0 := Quiver.Hom.op_inj hid_A
  have hid_Z : (𝟙 ZObj : ZObj ⟶ ZObj) = 0 := by
    apply equivC.{u}.functor.map_injective
    simpa [Functor.map_id, Functor.map_zero] using hid_C
  have h10 : (1 : ℤ) = 0 := by
    have := congr_arg (fun (φ : ZObj ⟶ ZObj) => φ.hom (1 : ℤ)) hid_Z
    simp at this
  omega

end OMA.Mo32173Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_32173.main) :=
  OMA.Mo32173Disproof.disproof_aux
