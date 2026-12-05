import OMAStatements.S_mo_477752

open CategoryTheory CategoryTheory.Limits Set Topology
open OMA.S_mo_477752

namespace OMA.S_mo_477752_Proof

universe u

private def mkObj (A : Type u) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [T2Space A] [LocallyCompactSpace A] : LCAb.{u} :=
  { carrier := A }

private def fn {A B : LCAb.{u}} (f : A ⟶ B) : A →ₜ+ B := f

private lemma hom_ext {A B : LCAb.{u}} {f g : A ⟶ B} (h : ∀ a : A, fn f a = fn g a) : f = g :=
  DFunLike.ext (fn f) (fn g) h

private def isoHomeomorph {A B : LCAb.{u}} (e : A ≅ B) : A ≃ₜ B where
  toFun := fn e.hom
  invFun := fn e.inv
  left_inv a := congrArg (fun k => fn k a) e.hom_inv_id
  right_inv b := congrArg (fun k => fn k b) e.inv_hom_id
  continuous_toFun := (fn e.hom).continuous
  continuous_invFun := (fn e.inv).continuous

section Terminal

private def terminalObj : LCAb.{u} :=
  letI : TopologicalSpace PUnit.{u + 1} := ⊥
  haveI : DiscreteTopology PUnit.{u + 1} := ⟨rfl⟩
  haveI : IsTopologicalAddGroup PUnit.{u + 1} :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  mkObj PUnit.{u + 1}

private def isTerminalObj : IsTerminal terminalObj.{u} :=
  IsTerminal.ofUniqueHom
    (fun _ =>
      { toFun := fun _ => PUnit.unit
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        continuous_toFun := continuous_const })
    (fun _ m => hom_ext fun a => Subsingleton.elim (α := PUnit.{u + 1}) (fn m a) PUnit.unit)

private lemma hasTerminalLCAb : HasTerminal LCAb.{u} :=
  isTerminalObj.hasTerminal

end Terminal

section Pullbacks

private def pullbackSubgroup {X Y S : LCAb.{u}} (f : X ⟶ S) (g : Y ⟶ S) :
    AddSubgroup (X × Y) where
  carrier := { p : X × Y | fn f p.1 = fn g p.2 }
  zero_mem' := by simp
  add_mem' := fun {p q} hp hq => by
    change fn f (p.1 + q.1) = fn g (p.2 + q.2)
    rw [map_add, map_add, hp, hq]
  neg_mem' := fun {p} hp => by
    change fn f (-p.1) = fn g (-p.2)
    rw [map_neg, map_neg, hp]

private lemma isClosed_pullbackSubgroup {X Y S : LCAb.{u}} (f : X ⟶ S) (g : Y ⟶ S) :
    IsClosed (pullbackSubgroup f g : Set (X × Y)) := by
  change IsClosed { p : X × Y | fn f p.1 = fn g p.2 }
  exact isClosed_eq ((fn f).continuous.comp continuous_fst) ((fn g).continuous.comp continuous_snd)

private def pullbackObj {X Y S : LCAb.{u}} (f : X ⟶ S) (g : Y ⟶ S) : LCAb.{u} :=
  letI : LocallyCompactSpace (pullbackSubgroup f g) :=
    (isClosed_pullbackSubgroup f g).isClosedEmbedding_subtypeVal.locallyCompactSpace
  mkObj (pullbackSubgroup f g)

private def pullbackFst {X Y S : LCAb.{u}} (f : X ⟶ S) (g : Y ⟶ S) :
    pullbackObj f g ⟶ X where
  toFun := fun p => p.1.1
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val

private def pullbackSnd {X Y S : LCAb.{u}} (f : X ⟶ S) (g : Y ⟶ S) :
    pullbackObj f g ⟶ Y where
  toFun := fun p => p.1.2
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val

private lemma pullback_condition {X Y S : LCAb.{u}} (f : X ⟶ S) (g : Y ⟶ S) :
    pullbackFst f g ≫ f = pullbackSnd f g ≫ g :=
  hom_ext fun p => p.2

private def pullbackCone {X Y S : LCAb.{u}} (f : X ⟶ S) (g : Y ⟶ S) : PullbackCone f g :=
  PullbackCone.mk (pullbackFst f g) (pullbackSnd f g) (pullback_condition f g)

private def pullbackConeIsLimit {X Y S : LCAb.{u}} (f : X ⟶ S) (g : Y ⟶ S) :
    IsLimit (pullbackCone f g) :=
  PullbackCone.IsLimit.mk (pullback_condition f g)
    (fun s =>
      { toFun := fun w => ⟨(fn s.fst w, fn s.snd w), by
          have h := congrArg (fun k => fn k w) s.condition
          exact h⟩
        map_zero' := Subtype.ext (Prod.ext (map_zero (fn s.fst)) (map_zero (fn s.snd)))
        map_add' := fun a b =>
          Subtype.ext (Prod.ext (map_add (fn s.fst) a b) (map_add (fn s.snd) a b))
        continuous_toFun := Continuous.subtype_mk
          ((fn s.fst).continuous.prodMk (fn s.snd).continuous) _ })
    (fun _ => hom_ext fun _ => rfl)
    (fun _ => hom_ext fun _ => rfl)
    (fun s m hm₁ hm₂ => hom_ext fun w => Subtype.ext (Prod.ext
      (congrArg (fun k => fn k w) hm₁)
      (congrArg (fun k => fn k w) hm₂)))

private lemma hasPullbacksLCAb : HasPullbacks LCAb.{u} :=
  @hasPullbacks_of_hasLimit_cospan LCAb.{u} _ fun {_ _ _} f g =>
    ⟨⟨pullbackCone f g, pullbackConeIsLimit f g⟩⟩

private lemma hasFiniteLimitsLCAb : HasFiniteLimits LCAb.{u} := by
  have : HasTerminal LCAb.{u} := hasTerminalLCAb
  have : HasPullbacks LCAb.{u} := hasPullbacksLCAb
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

end Pullbacks

section Coequalizers

private def coeqSubgroup {R A : LCAb.{u}} (f g : R ⟶ A) : AddSubgroup A :=
  (AddMonoidHom.range ((fn f).toAddMonoidHom - (fn g).toAddMonoidHom)).topologicalClosure

private lemma isClosed_coeqSubgroup {R A : LCAb.{u}} (f g : R ⟶ A) :
    IsClosed (coeqSubgroup f g : Set A) :=
  AddSubgroup.isClosed_topologicalClosure _

private def coeqObj {R A : LCAb.{u}} (f g : R ⟶ A) : LCAb.{u} :=
  haveI : IsClosed (coeqSubgroup f g : Set A) := isClosed_coeqSubgroup f g
  haveI : T3Space (A ⧸ coeqSubgroup f g) := QuotientAddGroup.instT3Space (coeqSubgroup f g)
  mkObj (A ⧸ coeqSubgroup f g)

private def coeqPi {R A : LCAb.{u}} (f g : R ⟶ A) : A ⟶ coeqObj f g where
  toFun := QuotientAddGroup.mk' (coeqSubgroup f g)
  map_zero' := map_zero _
  map_add' := map_add _
  continuous_toFun := QuotientAddGroup.continuous_mk

private lemma coeq_condition {R A : LCAb.{u}} (f g : R ⟶ A) :
    f ≫ coeqPi f g = g ≫ coeqPi f g := by
  refine hom_ext fun r => ?_
  change QuotientAddGroup.mk (fn f r) = QuotientAddGroup.mk (fn g r)
  rw [QuotientAddGroup.eq]
  have hmem : fn f r - fn g r ∈ coeqSubgroup f g :=
    AddSubgroup.le_topologicalClosure _ ⟨r, rfl⟩
  have hneg : -(fn f r) + fn g r = -(fn f r - fn g r) := by abel
  rw [hneg]
  exact (coeqSubgroup f g).neg_mem hmem

private def coeqCofork {R A : LCAb.{u}} (f g : R ⟶ A) : Cofork f g :=
  Cofork.ofπ (coeqPi f g) (coeq_condition f g)

private def coeqCoforkIsColimit {R A : LCAb.{u}} (f g : R ⟶ A) :
    IsColimit (coeqCofork f g) :=
  Cofork.IsColimit.mk _
    (fun s =>
      have hker_closed : IsClosed ((fn s.π).toAddMonoidHom.ker : Set A) :=
        isClosed_singleton.preimage (fn s.π).continuous
      have hrange_le : AddMonoidHom.range ((fn f).toAddMonoidHom - (fn g).toAddMonoidHom) ≤
          (fn s.π).toAddMonoidHom.ker := by
        rintro _ ⟨r, rfl⟩
        change fn s.π (fn f r - fn g r) = 0
        rw [map_sub]
        have h := congrArg (fun k => fn k r) s.condition
        exact sub_eq_zero.mpr h
      have hle : coeqSubgroup f g ≤ (fn s.π).toAddMonoidHom.ker :=
        AddSubgroup.topologicalClosure_minimal _ hrange_le hker_closed
      let hom : (A ⧸ coeqSubgroup f g) →+ s.pt :=
        QuotientAddGroup.lift (coeqSubgroup f g) (fn s.π).toAddMonoidHom fun a ha => hle ha
      { toAddMonoidHom := hom
        continuous_toFun := by
          change Continuous (hom : (A ⧸ coeqSubgroup f g) → s.pt)
          rw [(QuotientAddGroup.isQuotientMap_mk (coeqSubgroup f g)).continuous_iff]
          exact (fn s.π).continuous })
    (fun _ => hom_ext fun _ => rfl)
    (fun s m hm => hom_ext fun q => by
      induction q using QuotientAddGroup.induction_on with
      | H a =>
        exact congrArg (fun k => fn k a) hm)

private lemma hasCoequalizersLCAb : HasCoequalizers LCAb.{u} :=
  @hasCoequalizers_of_hasColimit_parallelPair LCAb.{u} _ fun {_ _} f g =>
    ⟨⟨coeqCofork f g, coeqCoforkIsColimit f g⟩⟩

end Coequalizers

section RegularEpis

private lemma isOpenMap_and_surjective_of_isRegularEpi {A B : LCAb.{u}} (e : A ⟶ B)
    (he : IsRegularEpi e) : IsOpenMap (fn e) ∧ Function.Surjective (fn e) := by
  obtain ⟨re⟩ := he.regularEpi
  let iso : coeqObj re.left re.right ≅ B :=
    IsColimit.coconePointUniqueUpToIso (coeqCoforkIsColimit re.left re.right) re.isColimit
  have hcomp : coeqPi re.left re.right ≫ iso.hom = e :=
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (coeqCoforkIsColimit re.left re.right) re.isColimit WalkingParallelPair.one
  have hfun : (fn e : A → B) = (isoHomeomorph iso : coeqObj re.left re.right → B) ∘
      (QuotientAddGroup.mk : A → A ⧸ coeqSubgroup re.left re.right) := by
    funext a
    exact (congrArg (fun k => fn k a) hcomp).symm
  rw [hfun]
  exact ⟨(isoHomeomorph iso).isOpenMap.comp QuotientAddGroup.isOpenMap_coe,
    (isoHomeomorph iso).surjective.comp QuotientAddGroup.mk_surjective⟩

private lemma isRegularEpi_of_isOpenMap_surjective {A B : LCAb.{u}} (e : A ⟶ B)
    (he_open : IsOpenMap (fn e)) (he_surj : Function.Surjective (fn e)) : IsRegularEpi e := by
  let K : AddSubgroup A := (fn e).toAddMonoidHom.ker
  have hK_closed : IsClosed (K : Set A) := isClosed_singleton.preimage (fn e).continuous
  have hK_lc : LocallyCompactSpace K := hK_closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let Kobj : LCAb.{u} := mkObj K
  let ι : Kobj ⟶ A :=
    { toFun := Subtype.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      continuous_toFun := continuous_subtype_val }
  let z : Kobj ⟶ A :=
    { toFun := fun _ => 0
      map_zero' := rfl
      map_add' := fun _ _ => (add_zero 0).symm
      continuous_toFun := continuous_const }
  have hw : ι ≫ e = z ≫ e := by
    refine hom_ext fun k => ?_
    change fn e k.1 = fn e 0
    rw [map_zero]
    exact k.2
  let qEquiv : (A ⧸ K) ≃+ B :=
    QuotientAddGroup.quotientKerEquivOfSurjective (fn e).toAddMonoidHom he_surj
  have hquot : IsQuotientMap (fn e) := he_open.isQuotientMap (fn e).continuous he_surj
  have hdesc_le : ∀ s : Cofork ι z, K ≤ (fn s.π).toAddMonoidHom.ker := by
    intro s a ha
    have h := congrArg (fun k => fn k (⟨a, ha⟩ : Kobj)) s.condition
    change fn s.π a = fn s.π 0 at h
    rwa [map_zero] at h
  let descHom : ∀ s : Cofork ι z, B →+ s.pt := fun s =>
    (QuotientAddGroup.lift K (fn s.π).toAddMonoidHom (hdesc_le s)).comp qEquiv.symm.toAddMonoidHom
  have hdesc_apply : ∀ (s : Cofork ι z) (a : A), descHom s (fn e a) = fn s.π a := by
    intro s a
    change QuotientAddGroup.lift K (fn s.π).toAddMonoidHom (hdesc_le s)
      (qEquiv.symm (fn e a)) = fn s.π a
    have hq : qEquiv (QuotientAddGroup.mk a) = fn e a := rfl
    rw [← hq, qEquiv.symm_apply_apply]
    rfl
  let desc : ∀ s : Cofork ι z, B ⟶ s.pt := fun s =>
    { toAddMonoidHom := descHom s
      continuous_toFun := by
        change Continuous (descHom s : B → s.pt)
        rw [hquot.continuous_iff]
        have hcomp : (descHom s : B → s.pt) ∘ (fn e : A → B) = (fn s.π : A → s.pt) :=
          funext (hdesc_apply s)
        rw [hcomp]
        exact (fn s.π).continuous }
  refine ⟨⟨{
    W := Kobj
    left := ι
    right := z
    w := hw
    isColimit := Cofork.IsColimit.mk _ desc
      (fun s => hom_ext fun a => hdesc_apply s a)
      (fun s m hm => hom_ext fun b => by
        obtain ⟨a, rfl⟩ := he_surj b
        have h1 := congrArg (fun k => fn k a) hm
        change fn m (fn e a) = fn s.π a at h1
        rw [h1]
        exact (hdesc_apply s a).symm)
  }⟩⟩

private lemma pullbackSnd_isOpenMap_and_surjective {X Y S : LCAb.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (hg_open : IsOpenMap (fn g))
    (hg_surj : Function.Surjective (fn g)) :
    IsOpenMap (fn (pullbackSnd g f)) ∧ Function.Surjective (fn (pullbackSnd g f)) := by
  constructor
  · intro W hW
    obtain ⟨O, hO_open, rfl⟩ :=
      isOpen_induced_iff.mp
        (hW : @IsOpen (pullbackSubgroup g f) (TopologicalSpace.induced Subtype.val inferInstance) W)
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨⟨⟨y₀, x₀⟩, hp₀⟩, hO₀, rfl⟩
    obtain ⟨U, V, hU_open, hV_open, hy₀U, hx₀V, hUV_sub⟩ :=
      isOpen_prod_iff.mp hO_open y₀ x₀ hO₀
    refine ⟨V ∩ (fn f) ⁻¹' ((fn g) '' U), ?_,
      hV_open.inter ((hg_open U hU_open).preimage (fn f).continuous),
      ⟨hx₀V, ⟨y₀, hy₀U, hp₀⟩⟩⟩
    rintro x ⟨hxV, ⟨y, hyU, hgy⟩⟩
    exact ⟨⟨(y, x), hgy⟩, hUV_sub ⟨hyU, hxV⟩, rfl⟩
  · intro x
    obtain ⟨y, hy⟩ := hg_surj (fn f x)
    exact ⟨⟨(y, x), hy⟩, rfl⟩

private lemma regularEpi_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange (MorphismProperty.regularEpi LCAb.{u}) where
  of_isPullback {X Y Y' S} f g f' g' sq hg := by
    rw [MorphismProperty.regularEpi_iff] at hg ⊢
    obtain ⟨hg_open, hg_surj⟩ := isOpenMap_and_surjective_of_isRegularEpi g hg
    obtain ⟨hπ₂_open, hπ₂_surj⟩ := pullbackSnd_isOpenMap_and_surjective f g hg_open hg_surj
    let iso : Y' ≅ pullbackObj g f :=
      IsLimit.conePointUniqueUpToIso sq.isLimit (pullbackConeIsLimit g f)
    have hcomp : iso.hom ≫ pullbackSnd g f = g' :=
      IsLimit.conePointUniqueUpToIso_hom_comp sq.isLimit (pullbackConeIsLimit g f)
        WalkingCospan.right
    have hfun : (fn g' : Y' → X) = (fn (pullbackSnd g f) : pullbackObj g f → X) ∘
        (isoHomeomorph iso : Y' → pullbackObj g f) := by
      funext w
      exact (congrArg (fun k => fn k w) hcomp).symm
    refine isRegularEpi_of_isOpenMap_surjective g' ?_ ?_
    · rw [hfun]
      exact hπ₂_open.comp (isoHomeomorph iso).isOpenMap
    · rw [hfun]
      exact hπ₂_surj.comp (isoHomeomorph iso).surjective

end RegularEpis

private theorem regularLCAb : CategoryTheory.Regular LCAb.{u} where
  out := hasFiniteLimitsLCAb.out
  hasCoequalizer_of_isKernelPair _ := by
    have : HasCoequalizers LCAb.{u} := hasCoequalizersLCAb
    infer_instance
  regularEpiIsStableUnderBaseChange := regularEpi_isStableUnderBaseChange

end OMA.S_mo_477752_Proof

theorem OMA.solution : type_of% @OMA.S_mo_477752.main :=
  OMA.S_mo_477752_Proof.regularLCAb
