import OMAStatements.S_mo_403013
open Filter Set TopologicalSpace

namespace EtaleAB6

open OMA.S_mo_403013

def OpenAB6 (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (J : Type) (I : J → Type) (U : ∀ j, I j → Opens X),
    (∀ j, Nonempty (I j)) →
    (∀ j, Directed (· ≤ ·) (U j)) →
    (⨅ j, ⨆ i, U j i) = ⨆ f : (j : J) → I j, ⨅ j, U j (f j)

theorem compactNeighborhoods (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] :
    OpenAB6 X := by
  intro J I U hI hU
  apply le_antisymm
  · intro x hx
    let V : Opens X := ⨅ j, ⨆ i, U j i
    obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_subset V.isOpen hx
    have hcover (j : J) : ∃ i : I j, K ⊆ (U j i : Set X) := by
      letI := hI j
      apply hK.elim_directed_cover (fun i => (U j i : Set X)) (fun i => (U j i).isOpen)
      · rw [← Opens.coe_iSup]
        exact hKV.trans (show V ≤ ⨆ i, U j i from iInf_le _ j)
      · exact hU j
    choose f hf using hcover
    let W : Opens X := ⟨interior K, isOpen_interior⟩
    have hW : W ≤ ⨅ j, U j (f j) := le_iInf fun j => interior_subset.trans (hf j)
    exact (hW.trans (le_iSup (fun g : (j : J) → I j => ⨅ j, U j (g j)) f)) hxK
  · apply iSup_le
    intro f
    exact le_iInf fun j => (iInf_le (fun j => U j (f j)) j).trans (le_iSup (U j) (f j))

def Center := {a : ℝ // Irrational a}

def Radius := {r : ℝ // 0 < r}

def outside (a : Center) (r : Radius) : Opens ℚ :=
  ⟨{q | r.1 < dist (q : ℝ) a.1},
    isOpen_lt continuous_const (Rat.continuous_coe_real.dist continuous_const)⟩

private theorem covers (a : Center) : (⨆ r, outside a r) = ⊤ := by
  apply top_unique
  intro q _
  rw [← SetLike.mem_coe, Opens.coe_iSup, mem_iUnion]
  have h : 0 < dist (q : ℝ) a.1 := dist_pos.mpr fun h => a.2 ⟨q, h⟩
  exact ⟨⟨dist (q : ℝ) a.1 / 2, by positivity⟩, by
    change dist (q : ℝ) a.1 / 2 < dist (q : ℝ) a.1
    linarith⟩

private theorem outsideDirected (a : Center) : Directed (· ≤ ·) (outside a) := by
  intro r s
  refine ⟨⟨min r.1 s.1, lt_min r.2 s.2⟩, ?_, ?_⟩
  · intro q hq
    exact lt_of_le_of_lt (min_le_left r.1 s.1) hq
  · intro q hq
    exact lt_of_le_of_lt (min_le_right r.1 s.1) hq

private theorem zeroOutsideMeet (f : Center → Radius) :
    (0 : ℚ) ∉ (⨅ a, outside a (f a) : Opens ℚ) := by
  let W : Opens ℚ := ⨅ a, outside a (f a)
  intro h0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp W.isOpen 0 h0
  let b : ℝ := (δ : ℝ) / 2
  obtain ⟨z, hz, hz0, hzb⟩ := exists_irrational_btwn (show 0 < b by positivity)
  let a : Center := ⟨z, hz⟩
  let ρ : ℝ := min (f a).1 b
  have hρ : 0 < ρ := lt_min (f a).2 (by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a.1 < a.1 + ρ by linarith)
  have hdist : dist (q : ℝ) a.1 < ρ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq1.le)]
    linarith
  have hqW : q ∈ W := by
    apply hball
    have hq0 : 0 < (q : ℝ) := hz0.trans hq1
    have hqδ : (q : ℝ) < δ := by
      have hρb : ρ ≤ b := min_le_right _ _
      dsimp [b] at hzb hρb
      linarith
    have hdist0 : dist (q : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hq0]
      exact hqδ
    simpa [Metric.mem_ball, ← Rat.dist_cast] using hdist0
  have hc : q ∈ outside a (f a) := (iInf_le (fun a => outside a (f a)) a) hqW
  exact (not_lt_of_ge ((le_of_lt hdist).trans (min_le_left _ _))) hc

theorem rationalsFail : ¬ OpenAB6 ℚ := by
  intro h
  have he := h Center (fun _ => Radius) outside
    (fun _ => ⟨⟨1, zero_lt_one⟩⟩) outsideDirected
  simp only [covers, iInf_top] at he
  have h0 : (0 : ℚ) ∈ (⨆ f : Center → Radius, ⨅ a, outside a (f a) : Opens ℚ) := by
    rw [← he]
    exact Set.mem_univ _
  rw [← SetLike.mem_coe, Opens.coe_iSup, mem_iUnion] at h0
  obtain ⟨f, hf⟩ := h0
  exact zeroOutsideMeet f hf

theorem realOpenNoncompact {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ IsCompact U := by
  intro hK
  rcases isClopen_iff.mp ⟨hK.isClosed, hU⟩ with hempty | huniv
  · exact hne.ne_empty hempty
  · exact noncompact_univ ℝ (huniv ▸ hK)

end EtaleAB6

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace EtaleAB6

open OMA.S_mo_403013

abbrev VectorSheaf (X : TopCat) := TopCat.Sheaf (ModuleCat ℚ) X
abbrev Line := ModuleCat.of ℚ ℚ

private noncomputable def sky {X : TopCat} (x : X) : VectorSheaf X := by
  classical
  exact skyscraperSheaf x Line

private noncomputable abbrev stalkAt {X : TopCat} (x : X) :=
  TopCat.Sheaf.forget (ModuleCat ℚ) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x

private noncomputable def centerIso {X : TopCat} (x : X) :
    (stalkAt x).obj (sky x) ≅ Line := by
  classical
  exact skyscraperPresheafStalkOfSpecializes x Line specializes_rfl

private theorem awayZero {X : TopCat} [T1Space X] {x y : X} (h : x ≠ y) :
    IsZero ((stalkAt y).obj (sky x)) := by
  classical
  exact (skyscraperPresheafStalkOfNotSpecializesIsTerminal x Line
    (fun hs => h (specializes_iff_eq.mp hs))).isZero

private theorem lineNonzero : ¬ IsZero Line := by
  rw [ModuleCat.isZero_iff_subsingleton]
  exact not_subsingleton ℚ

private theorem skySimple {X : TopCat} [T1Space X] (x : X) :
    Simple (sky x) := by
  classical
  constructor
  intro F f hf
  constructor
  · intro hi hz
    letI : Epi f := inferInstance
    have hzSky := IsZero.of_epi_eq_zero f hz
    exact lineNonzero ((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero (sky x)).1
      hzSky x |>.of_iso (centerIso x).symm)
  · intro hn
    have atAway {y : X} (hy : x ≠ y) : IsZero ((stalkAt y).obj F) :=
      IsZero.of_mono ((stalkAt y).map f) (awayZero hy)
    have htip : (stalkAt x).map f ≠ 0 := by
      intro hz
      have hzero : IsZero F := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero F).2 (by
        intro y
        by_cases hy : x = y
        · subst y
          exact IsZero.of_mono_eq_zero ((stalkAt x).map f) hz
        · exact atAway hy)
      exact hn (hzero.eq_of_src f 0)
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso f).2
    intro y
    change IsIso ((stalkAt y).map f)
    by_cases hy : x = y
    · subst y
      letI : Simple Line := (simple_iff_isSimpleModule' Line).2 inferInstance
      letI : Simple ((stalkAt x).obj (sky x)) := Simple.of_iso (centerIso x)
      exact isIso_of_mono_of_nonzero htip
    · exact isIso_of_source_target_iso_zero _ (atAway hy).isoZero (awayZero hy).isoZero

theorem simpleQuotients (X : TopCat) [T1Space X]
    (F : VectorSheaf X) (hF : ¬ IsZero F) :
    ∃ (S : VectorSheaf X) (f : F ⟶ S), Simple S ∧ Epi f := by
  classical
  have hex : ∃ x : X, ¬ IsZero ((stalkAt x).obj F) := by
    by_contra! h
    exact hF ((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero F).2 h)
  obtain ⟨x, hx⟩ := hex
  let V := (stalkAt x).obj F
  haveI : Nontrivial V := not_subsingleton_iff_nontrivial.1 (fun h => hx
    (ModuleCat.isZero_iff_subsingleton.2 h))
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨ell, hell⟩ := Module.Projective.exists_dual_eq_one ℚ hv
  let g : V ⟶ Line := ModuleCat.ofHom ell
  have hg : g ≠ 0 := by
    intro e
    have he := congrArg (fun u : V ⟶ Line => u v) e
    change ell v = 0 at he
    rw [hell] at he
    exact one_ne_zero he
  let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat ℚ) x
  let f : F ⟶ sky x := adj.homEquiv F Line g
  have hf : f ≠ 0 := by
    intro hf
    apply hg
    apply (adj.homEquiv F Line).injective
    rw [adj.homAddEquiv_zero F Line]
    exact hf
  letI : Simple (sky x) := skySimple x
  exact ⟨sky x, f, inferInstance, epi_of_nonzero_to_simple hf⟩

end EtaleAB6

open CategoryTheory CategoryTheory.Limits Filter Opposite Set TopologicalSpace
open scoped Topology

namespace EtaleAB6

open OMA.S_mo_403013

variable {X : TopCat} (F : TopCat.Presheaf (ModuleCat ℚ) X)

private def germsOf (U : Opens X) (s : F.obj (op U)) : Set F.EtaleSpace :=
  {z | ∃ h : z.base ∈ U, z.germ = F.germ U z.base h s}

private noncomputable def chart (U : Opens X) (s : F.obj (op U)) (x : U) : F.EtaleSpace :=
  ⟨x.1, F.germ U x.1 x.2 s⟩

private theorem germsOfOpen (U : Opens X) (s : F.obj (op U)) : IsOpen (germsOf F U s) := by
  apply isOpen_generateFrom_of_mem
  exact ⟨U, s, rfl⟩

private theorem chartContinuous (U : Opens X) (s : F.obj (op U)) :
    Continuous (chart F U s) := by
  apply continuous_generateFrom_iff.2
  rintro _ ⟨V, t, rfl⟩
  apply isOpen_iff_mem_nhds.2
  intro x hx
  obtain ⟨hxV, heq⟩ := hx
  have heq' : F.germ U x.1 x.2 s = F.germ V x.1 hxV t := heq
  obtain ⟨W, hxW, iWU, iWV, hW⟩ := F.germ_eq x.1 x.2 hxV s t heq'
  apply Filter.mem_of_superset ((W.isOpen.preimage continuous_subtype_val).mem_nhds hxW)
  intro y hy
  have hyW : y.1 ∈ W := hy
  refine ⟨iWV.le hyW, ?_⟩
  change F.germ U y.1 y.2 s = F.germ V y.1 (iWV.le hyW) t
  rw [← F.germ_res_apply iWU y.1 hyW s, hW, F.germ_res_apply]

private theorem chartOpen (U : Opens X) (s : F.obj (op U)) :
    IsOpenMap (chart F U s) := by
  intro V hV
  have hform : chart F U s '' V =
      germsOf F U s ∩ (TopCat.Presheaf.EtaleSpace.base ⁻¹' (Subtype.val '' V)) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x.2, rfl⟩, ⟨x, hx, rfl⟩⟩
    · rintro ⟨⟨hyU, hg⟩, x, hx, he⟩
      use x, hx
      rcases z with ⟨y, v⟩
      change x.1 = y at he
      subst y
      change v = F.germ U x.1 hyU s at hg
      exact congrArg (fun w => (⟨x.1, w⟩ : F.EtaleSpace)) hg.symm
  rw [hform]
  exact (germsOfOpen F U s).inter
    ((U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hV).preimage
      (TopCat.Presheaf.EtaleSpace.continuous_base F))

theorem etaleSpaceLocallyCompact [LocallyCompactSpace X] : LocallyCompactSpace F.EtaleSpace := by
  constructor
  intro z N hN
  obtain ⟨U, hzU, s, hs⟩ := F.exists_germ_eq z.germ
  let x : U := ⟨z.base, hzU⟩
  have hz : chart F U s x = z := by
    cases z with
    | mk y v => exact congrArg (fun w => (⟨y, w⟩ : F.EtaleSpace)) hs
  haveI : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have hpre : chart F U s ⁻¹' N ∈ 𝓝 x := by
    have hN' : N ∈ 𝓝 (chart F U s x) := hz.symm ▸ hN
    exact (chartContinuous F U s).continuousAt hN'
  obtain ⟨K, hKx, hKN, hK⟩ := local_compact_nhds hpre
  refine ⟨chart F U s '' K, ?_, image_subset_iff.2 hKN, hK.image (chartContinuous F U s)⟩
  simpa only [hz] using (chartOpen F U s).image_mem_nhds hKx

end EtaleAB6

open CategoryTheory CategoryTheory.Limits Filter Opposite Set TopCat.Presheaf TopologicalSpace

namespace EtaleAB6

open OMA.S_mo_403013

variable {X : TopCat}

theorem stalkImageOpen {F G : TopCat.Presheaf (ModuleCat ℚ) X} (f : F ⟶ G) :
    IsOpen {z : G.EtaleSpace | ∃ v : F.stalk z.base,
      (stalkFunctor (ModuleCat ℚ) z.base).map f v = z.germ} := by
  apply isOpen_iff_mem_nhds.2
  rintro z ⟨v, hv⟩
  obtain ⟨U, hz, s, hs⟩ := F.exists_germ_eq v
  have hsection : G.germ U z.base hz (f.app (op U) s) = z.germ := by
    rw [← stalkFunctor_map_germ_apply, hs, hv]
  filter_upwards [z.eventually_nhds hz (f.app (op U) s) hsection] with y hy
  obtain ⟨hyU, hyg⟩ := hy
  exact ⟨F.germ U y.base hyU s, by rw [stalkFunctor_map_germ_apply, hyg]⟩

theorem sheafMapZero {F G : TopCat.Sheaf (ModuleCat ℚ) X} (f : F ⟶ G)
    (h : ∀ x : X, (stalkFunctor (ModuleCat ℚ) x).map f.hom = 0) : f = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  ext U s
  apply section_ext G U.unop
  intro x hx
  change G.presheaf.germ U.unop x hx (f.hom.app U s) = G.presheaf.germ U.unop x hx 0
  rw [← stalkFunctor_map_germ_apply U.unop x hx f.hom s, h x]
  change ((0 : F.presheaf.stalk x ⟶ G.presheaf.stalk x).hom) _ = _
  simp

end EtaleAB6

open CategoryTheory CategoryTheory.Limits Filter Opposite Set TopCat.Presheaf TopologicalSpace

namespace EtaleAB6

open OMA.S_mo_403013

private noncomputable abbrev stalkEvaluation {X : TopCat} (x : X) :=
  TopCat.Sheaf.forget (ModuleCat ℚ) X ⋙ stalkFunctor (ModuleCat ℚ) x

noncomputable def subobjectOpens {X : TopCat} {F : Sheaves X} (S : Subobject F) :
    Opens F.presheaf.EtaleSpace :=
  ⟨{z | ∃ v, (stalkEvaluation z.base).map S.arrow v = z.germ},
    stalkImageOpen S.arrow.hom⟩

private theorem stalkArrowMono {X : TopCat} {F : Sheaves X} (S : Subobject F) (x : X) :
    Mono ((stalkEvaluation x).map S.arrow) :=
  Functor.map_mono (stalkEvaluation x) _

theorem subobjectOpensMonotone {X : TopCat} {F : Sheaves X} :
    Monotone (subobjectOpens (F := F)) := by
  intro S T h z hz
  obtain ⟨v, hv⟩ := hz
  let L := stalkEvaluation z.base
  refine ⟨L.map (Subobject.ofLE S T h) v, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Subobject.ofLE_arrow, hv]

theorem subobjectLeOfOpensLe {X : TopCat} {F : Sheaves X} {S T : Subobject F}
    (h : subobjectOpens S ≤ subobjectOpens T) : S ≤ T := by
  have hc : S.arrow ≫ cokernel.π T.arrow = 0 := by
    apply sheafMapZero
    intro x
    let L := stalkEvaluation x
    change L.map (S.arrow ≫ cokernel.π T.arrow) = 0
    ext v
    have hz : (⟨x, L.map S.arrow v⟩ : F.presheaf.EtaleSpace) ∈ subobjectOpens S := ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := h hz
    change L.map T.arrow w = L.map S.arrow v at hw
    rw [Functor.map_comp, ConcreteCategory.comp_apply, ← hw, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, cokernel.condition, Functor.map_zero]
    rfl
  exact Subobject.le_of_comm (Abelian.monoLift T.arrow S.arrow hc)
    (Abelian.monoLift_comp T.arrow S.arrow hc)

private noncomputable def sigmaArrow {X : TopCat} {F : Sheaves X} {I : Type}
    (S : I → Subobject F) : (∐ fun i => (S i : Sheaves X)) ⟶ F :=
  Sigma.desc (fun i => (S i).arrow)

private theorem imageOfSigmaArrow {X : TopCat} {F : Sheaves X} {I : Type}
    (S : I → Subobject F) : imageSubobject (sigmaArrow S) = ⨆ i, S i := by
  apply le_antisymm
  · apply imageSubobject_le _ (Sigma.desc (fun i => Subobject.ofLE _ _ (le_iSup S i)))
    apply Sigma.hom_ext
    intro i
    simp [sigmaArrow]
  · apply iSup_le
    intro i
    apply Subobject.le_of_comm
      (Sigma.ι (fun i => (S i : Sheaves X)) i ≫ factorThruImageSubobject _)
    rw [Category.assoc, imageSubobject_arrow_comp]
    simp [sigmaArrow]

private noncomputable def fiberRange {X : TopCat} {F : Sheaves X} (S : Subobject F) (x : X) :
    Submodule ℚ ((stalkEvaluation x).obj F) := LinearMap.range ((stalkEvaluation x).map S.arrow).hom

private theorem fiberRangeMonotone {X : TopCat} {F : Sheaves X} (x : X) :
    Monotone (fun S : Subobject F => fiberRange S x) := by
  intro S T h v hv
  obtain ⟨w, hw⟩ := hv
  let L := stalkEvaluation x
  refine ⟨L.map (Subobject.ofLE S T h) w, ?_⟩
  change L.map T.arrow (L.map (Subobject.ofLE S T h) w) = v
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Subobject.ofLE_arrow]
  exact hw

theorem subobjectOpensDirectedSup {X : TopCat} {F : Sheaves X} {I : Type} [Nonempty I]
    (S : I → Subobject F) (hS : Directed (· ≤ ·) S) :
    subobjectOpens (⨆ i, S i) = ⨆ i, subobjectOpens (S i) := by
  apply le_antisymm
  · intro z hz
    let L := stalkEvaluation z.base
    let f := sigmaArrow S
    let R : Submodule ℚ (L.obj F) := ⨆ i, fiberRange (S i) z.base
    let q : L.obj F ⟶ ModuleCat.of ℚ ((L.obj F) ⧸ R) := ModuleCat.ofHom R.mkQ
    have hq : L.map f ≫ q = 0 := by
      have hC := isColimitOfPreserves L
        (coproductIsCoproduct (fun i => (S i : Sheaves X)))
      apply hC.hom_ext
      rintro ⟨i⟩
      let ι := Sigma.ι (fun i => (S i : Sheaves X)) i
      change L.map ι ≫ L.map f ≫ q = L.map ι ≫ 0
      rw [← Category.assoc, ← L.map_comp]
      simp only [ι, f, sigmaArrow, Sigma.ι_desc, comp_zero]
      ext v
      exact (Submodule.Quotient.mk_eq_zero R).mpr
        ((le_iSup (fun i => fiberRange (S i) z.base) i) ⟨v, rfl⟩)
    rw [← imageOfSigmaArrow S] at hz
    obtain ⟨v, hv⟩ := hz
    obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective
      (L.map (factorThruImageSubobject f))).1 (Functor.map_epi L _) v
    have he : L.map f w = z.germ := by
      rw [← imageSubobject_arrow_comp f, L.map_comp, ConcreteCategory.comp_apply, hw]
      exact hv
    have hzR : z.germ ∈ R := by
      apply (Submodule.Quotient.mk_eq_zero R).mp
      have hzero := congrArg (fun m : L.obj (∐ fun i => (S i : Sheaves X)) ⟶ _ => m w) hq
      rw [ConcreteCategory.comp_apply, he] at hzero
      exact hzero
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _
      (Directed.mono_comp (· ≤ ·) (fiberRangeMonotone z.base) hS)).1 hzR
    exact (le_iSup (fun i => subobjectOpens (S i)) i) hi
  · exact iSup_le fun i => subobjectOpensMonotone (le_iSup S i)

end EtaleAB6

open CategoryTheory CategoryTheory.Limits Filter Opposite Set TopCat.Presheaf TopologicalSpace

namespace EtaleAB6

open OMA.S_mo_403013

private noncomputable abbrev sectionEvaluation {X : TopCat} (U : Opens X) :=
  CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ) ⋙
    (CategoryTheory.evaluation (Opens X)ᵒᵖ (ModuleCat.{0} ℚ)).obj (op U)

private noncomputable def piArrow {X : TopCat} {F : Sheaves X} {J : Type} (S : J → Subobject F) :
    F ⟶ ∏ᶜ fun j => cokernel (S j).arrow :=
  Pi.lift (fun j => cokernel.π (S j).arrow)

private theorem kernelOfPiArrow {X : TopCat} {F : Sheaves X} {J : Type} (S : J → Subobject F) :
    kernelSubobject (piArrow S) = ⨅ j, S j := by
  apply le_antisymm
  · apply le_iInf
    intro j
    let M := kernelSubobject (piArrow S)
    have h : M.arrow ≫ cokernel.π (S j).arrow = 0 := by
      rw [show cokernel.π (S j).arrow = piArrow S ≫ Pi.π _ j by simp [piArrow],
        ← Category.assoc, kernelSubobject_arrow_comp, zero_comp]
    exact Subobject.le_of_comm (Abelian.monoLift (S j).arrow M.arrow h)
      (Abelian.monoLift_comp (S j).arrow M.arrow h)
  · let M : Subobject F := ⨅ j, S j
    have h : M.arrow ≫ piArrow S = 0 := by
      apply Pi.hom_ext
      intro j
      rw [Category.assoc, piArrow, Pi.lift_π, zero_comp]
      rw [← Subobject.ofLE_arrow (iInf_le S j), Category.assoc, cokernel.condition, comp_zero]
    change M ≤ kernelSubobject (piArrow S)
    exact Subobject.le_of_comm (factorThruKernelSubobject _ _ h) (by simp)

private noncomputable def elementArrow {V : ModuleCat ℚ} (v : V) :
    ModuleCat.of ℚ ℚ ⟶ V :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V v)

private theorem elementArrow_one {V : ModuleCat ℚ} (v : V) : elementArrow v 1 = v :=
  LinearMap.toSpanSingleton_apply_one ℚ V v

private theorem elementArrow_comp_zero {V W : ModuleCat ℚ} (f : V ⟶ W) (v : V)
    (hv : f v = 0) : elementArrow v ≫ f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change f.hom (a • v) = 0
  rw [map_smul]
  change a • f v = 0
  simp [hv]

private theorem sectionKernelLift {X : TopCat} {F G : Sheaves X} (f : F ⟶ G)
    (U : Opens X) (s : (sectionEvaluation U).obj F)
    (hs : (sectionEvaluation U).map f s = 0) :
    ∃ t : (sectionEvaluation U).obj (kernel f),
      (sectionEvaluation U).map (kernel.ι f) t = s := by
  let L := sectionEvaluation U
  have hc := isLimitOfHasKernelOfPreservesLimit L f
  let c : KernelFork (L.map f) :=
    KernelFork.ofι (elementArrow s) (elementArrow_comp_zero (L.map f) s hs)
  let v : ModuleCat.of ℚ ℚ ⟶ L.obj (kernel f) := hc.lift c
  have hv : v ≫ L.map (kernel.ι f) = elementArrow s := hc.fac c WalkingParallelPair.zero
  refine ⟨v (1 : ℚ), ?_⟩
  exact (congrArg (fun m : ModuleCat.of ℚ ℚ ⟶ L.obj F => m (1 : ℚ)) hv).trans
    (elementArrow_one s)

private theorem stalkZerosOnSection {X : TopCat} {F G : Sheaves X} (f : F ⟶ G)
    (U : Opens X) (s : F.presheaf.obj (op U))
    (h : ∀ (x : X) (hx : x ∈ U),
      (stalkEvaluation x).map f (F.presheaf.germ U x hx s) = 0) :
    (sectionEvaluation U).map f s = 0 := by
  apply section_ext G U
  intro x hx
  change G.presheaf.germ U x hx (f.hom.app (op U) s) =
    G.presheaf.germ U x hx 0
  exact (stalkFunctor_map_germ_apply U x hx f.hom s).symm.trans
    ((h x hx).trans (map_zero (G.presheaf.germ U x hx).hom).symm)

private theorem productZerosOnSection {X : TopCat} {F : Sheaves X} {J : Type}
    {T : J → Sheaves X} (e : ∀ j, F ⟶ T j) (U : Opens X)
    (s : (sectionEvaluation U).obj F)
    (h : ∀ j, (sectionEvaluation U).map (e j) s = 0) :
    (sectionEvaluation U).map (Pi.lift e) s = 0 := by
  let L : Sheaves X ⥤ ModuleCat.{0} ℚ := sectionEvaluation U
  haveI : PreservesLimits L := (inferInstance : PreservesLimits (sectionEvaluation U))
  haveI : PreservesLimitsOfShape (Discrete J) L :=
    PreservesLimitsOfSize.preservesLimitsOfShape
  haveI : PreservesLimit (Discrete.functor T) L := PreservesLimitsOfShape.preservesLimit
  have hc := isLimitOfPreserves L (productIsProduct T)
  have he : elementArrow s ≫ L.map (Pi.lift e) = 0 := by
    apply hc.hom_ext
    rintro ⟨j⟩
    change (elementArrow s ≫ L.map (Pi.lift e)) ≫ L.map (Pi.π T j) =
      0 ≫ L.map (Pi.π T j)
    have hπ : L.map (Pi.lift e) ≫ L.map (Pi.π T j) = L.map (e j) :=
      (L.map_comp (Pi.lift e) (Pi.π T j)).symm.trans (congrArg L.map (Pi.lift_π e j))
    rw [Category.assoc, hπ, zero_comp]
    exact elementArrow_comp_zero _ _ (h j)
  have hh := congrArg (fun m : ModuleCat.of ℚ ℚ ⟶ L.obj (∏ᶜ T) => m (1 : ℚ)) he
  change L.map (Pi.lift e) (elementArrow s 1) = 0 at hh
  rwa [elementArrow_one] at hh

private theorem kernelGermLift {X : TopCat} {F G : Sheaves X} (f : F ⟶ G)
    (U : Opens X) (x : X) (hx : x ∈ U) (t : (kernel f).presheaf.obj (op U)) :
    (stalkEvaluation x).map (kernelSubobject f).arrow
      ((stalkEvaluation x).map (kernelSubobjectIso f).inv
        ((kernel f).presheaf.germ U x hx t)) =
      F.presheaf.germ U x hx ((sectionEvaluation U).map (kernel.ι f) t) := by
  let L := stalkEvaluation x
  let w : L.obj (kernel f) := (kernel f).presheaf.germ U x hx t
  have he : L.map (kernelSubobjectIso f).inv ≫ L.map (kernelSubobject f).arrow =
      L.map (kernel.ι f) := by rw [← L.map_comp, kernelSubobject_arrow']
  have hg := congrArg (fun m : L.obj (kernel f) ⟶ L.obj F => m w) he
  exact hg.trans (stalkFunctor_map_germ_apply U x hx (kernel.ι f).hom t)

theorem subobjectOpensInf {X : TopCat} {F : Sheaves X} {J : Type}
    (S : J → Subobject F) :
    subobjectOpens (⨅ j, S j) = ⨅ j, subobjectOpens (S j) := by
  apply le_antisymm
  · exact le_iInf fun j => subobjectOpensMonotone (iInf_le S j)
  · intro z hz
    let W := ⨅ j, subobjectOpens (S j)
    obtain ⟨U, hzU, s, hs⟩ := F.presheaf.exists_germ_eq z.germ
    let P : Set U := chart F.presheaf U s ⁻¹' (W : Set F.presheaf.EtaleSpace)
    let V : Opens X := ⟨Subtype.val '' P,
      U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
        (W.isOpen.preimage (chartContinuous F.presheaf U s))⟩
    have hVU : V ≤ U := by
      rintro x ⟨y, _, rfl⟩
      exact y.2
    have hzV : z.base ∈ V := by
      refine ⟨⟨z.base, hzU⟩, ?_, rfl⟩
      have hchart : chart F.presheaf U s ⟨z.base, hzU⟩ = z := by
        cases z with
        | mk x v => exact congrArg (fun w => (⟨x, w⟩ : F.presheaf.EtaleSpace)) hs
      change chart F.presheaf U s ⟨z.base, hzU⟩ ∈ W
      rw [hchart]
      exact hz
    let τ := F.presheaf.map (homOfLE hVU).op s
    have hgerms (x : X) (hx : x ∈ V) :
        (⟨x, F.presheaf.germ V x hx τ⟩ : F.presheaf.EtaleSpace) ∈ W := by
      obtain ⟨y, hy, rfl⟩ := hx
      change chart F.presheaf U s y ∈ W at hy
      change (⟨y.1, F.presheaf.germ V y.1 _ (F.presheaf.map (homOfLE hVU).op s)⟩ :
        F.presheaf.EtaleSpace) ∈ W
      have hres := F.presheaf.germ_res_apply (homOfLE hVU) y.1 (show y.1 ∈ V from ⟨y, hy, rfl⟩) s
      convert hy using 1
      exact congrArg (fun v => (⟨y.1, v⟩ : F.presheaf.EtaleSpace)) hres
    have hzero (j : J) : (sectionEvaluation V).map (cokernel.π (S j).arrow) τ = 0 := by
      apply stalkZerosOnSection
      intro x hx
      obtain ⟨v, hv⟩ := (iInf_le (fun j => subobjectOpens (S j)) j) (hgerms x hx)
      let L := stalkEvaluation x
      change L.map (S j).arrow v = F.presheaf.germ V x hx τ at hv
      change L.map (cokernel.π (S j).arrow) (F.presheaf.germ V x hx τ) = 0
      rw [← hv, ← ConcreteCategory.comp_apply, ← L.map_comp, cokernel.condition, L.map_zero]
      rfl
    let f := piArrow S
    obtain ⟨t, ht⟩ := sectionKernelLift f V τ
      (productZerosOnSection (fun j => cokernel.π (S j).arrow) V τ hzero)
    change ↥((kernel f).presheaf.obj (op V)) at t
    let L := stalkEvaluation z.base
    rw [← kernelOfPiArrow S]
    refine ⟨L.map (kernelSubobjectIso f).inv ((kernel f).presheaf.germ V z.base hzV t), ?_⟩
    exact (kernelGermLift f V z.base hzV t).trans
      ((congrArg (fun u => F.presheaf.germ V z.base hzV u) ht).trans
        ((F.presheaf.germ_res_apply (homOfLE hVU) z.base hzV s).trans hs))

theorem locallyCompactSheafAB6 (X : TopCat) [LocallyCompactSpace X] : SheafAB6 X := by
  intro F J I S hI hS
  haveI : LocallyCompactSpace F.presheaf.EtaleSpace := etaleSpaceLocallyCompact F.presheaf
  haveI : ∀ j, Nonempty (I j) := hI
  haveI : Nonempty ((j : J) → I j) := ⟨fun j => Classical.choice (hI j)⟩
  have hD : Directed (· ≤ ·) (fun f : (j : J) → I j => ⨅ j, S j (f j)) := by
    intro f g
    choose k hf hg using fun j => hS j (f j) (g j)
    refine ⟨k, le_iInf fun j => ?_, le_iInf fun j => ?_⟩
    · exact (iInf_le (fun j => S j (f j)) j).trans (hf j)
    · exact (iInf_le (fun j => S j (g j)) j).trans (hg j)
  have hO := compactNeighborhoods F.presheaf.EtaleSpace J I
    (fun j i => subobjectOpens (S j i)) hI
    (fun j => Directed.mono_comp (· ≤ ·) subobjectOpensMonotone (hS j))
  have hleft := subobjectOpensInf (fun j => ⨆ i, S j i)
  have hright := subobjectOpensDirectedSup _ hD
  have hl : (fun j => subobjectOpens (⨆ i, S j i)) =
      (fun j => ⨆ i, subobjectOpens (S j i)) :=
    funext fun j => subobjectOpensDirectedSup (S j) (hS j)
  have hr : (fun f : (j : J) → I j => subobjectOpens (⨅ j, S j (f j))) =
      (fun f => ⨅ j, subobjectOpens (S j (f j))) :=
    funext fun f => subobjectOpensInf (fun j => S j (f j))
  have hh := hleft.trans ((congrArg iInf hl).trans
    (hO.trans ((congrArg iSup hr).symm.trans hright.symm)))
  exact (subobjectLeOfOpensLe hh.le).antisymm (subobjectLeOfOpensLe hh.symm.le)

end EtaleAB6

open CategoryTheory CategoryTheory.Limits Filter Opposite Set TopCat.Presheaf TopologicalSpace

namespace EtaleAB6

open OMA.S_mo_403013

private abbrev linePresheaf (X : TopCat) : X.Presheaf (ModuleCat ℚ) :=
  (Functor.const (Opens X)ᵒᵖ).obj Line

private noncomputable abbrev constantLine (X : TopCat) : Sheaves X :=
  (CategoryTheory.constantSheaf (Opens.grothendieckTopology X) (ModuleCat ℚ)).obj Line

private noncomputable abbrev lineUnit (X : TopCat) :
    linePresheaf X ⟶ (constantLine X).presheaf :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology X) (linePresheaf X)

private noncomputable def lineGerm {X : TopCat} (x : X) :
    Line ⟶ (stalkEvaluation x).obj (constantLine X) :=
  (linePresheaf X).Γgerm x ≫ (stalkFunctor (ModuleCat ℚ) x).map (lineUnit X)

private theorem lineGermIsIso {X : TopCat} (x : X) : IsIso (lineGerm x) := by
  let D := (OpenNhds.inclusion x).op ⋙ linePresheaf X
  have hc : IsColimit (constCocone (OpenNhds x)ᵒᵖ Line : Cocone D) :=
    isColimitConstCocone _ _
  let e := (colimit.isColimit D).coconePointUniqueUpToIso hc
  let g := colimit.ι D (op ⟨⊤, True.intro⟩)
  have he : g ≫ e.hom = 𝟙 Line := by
    exact (colimit.isColimit D).fac _ (op ⟨⊤, True.intro⟩)
  have he' : g = e.inv := (cancel_mono e.hom).1 (he.trans e.inv_hom_id.symm)
  have hg : IsIso ((linePresheaf X).Γgerm x) := by
    change IsIso g
    rw [he']
    exact e.isIso_inv
  have hh : IsIso ((stalkFunctor (ModuleCat ℚ) x).map (lineUnit X)) :=
    stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℚ) (linePresheaf X)
  exact IsIso.comp_isIso' hg hh

private noncomputable def lineSection {X : TopCat} (U : Opens X) :
    (constantLine X).presheaf.obj (op U) := (lineUnit X).app (op U) (1 : ℚ)

private theorem lineSectionGerm {X : TopCat} (U : Opens X) (x : X) (hx : x ∈ U) :
    (constantLine X).presheaf.germ U x hx (lineSection U) = lineGerm x 1 := by
  have h : (linePresheaf X).germ U x hx (1 : ℚ) = (linePresheaf X).Γgerm x (1 : ℚ) :=
    (linePresheaf X).germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) x hx (1 : ℚ)
  exact (stalkFunctor_map_germ_apply U x hx (lineUnit X) (1 : ℚ)).symm.trans
    (congrArg (fun v => (stalkFunctor (ModuleCat ℚ) x).map (lineUnit X) v) h)

private noncomputable def linePoint {X : TopCat} (x : X) : (constantLine X).presheaf.EtaleSpace :=
  ⟨x, lineGerm x 1⟩

private theorem linePointContinuous (X : TopCat) : Continuous (linePoint (X := X)) := by
  have h := (chartContinuous (constantLine X).presheaf ⊤ (lineSection ⊤)).comp
    (Continuous.subtype_mk continuous_id (fun x : X => (show x ∈ (⊤ : Opens X) from True.intro)))
  convert h using 1
  funext x
  exact congrArg (fun g => (⟨x, g⟩ : (constantLine X).presheaf.EtaleSpace))
    (lineSectionGerm ⊤ x True.intro).symm

private noncomputable def pointEvaluation {X : TopCat} (x : X) : constantLine X ⟶ sky x := by
  classical
  haveI := lineGermIsIso x
  exact (stalkSkyscraperSheafAdjunction (C := ModuleCat ℚ) x).homEquiv
    (constantLine X) Line (inv (lineGerm x))

private theorem pointEvaluationNonzero {X : TopCat} (x : X) :
    (stalkEvaluation x).map (pointEvaluation x) (lineGerm x 1) ≠ 0 := by
  classical
  haveI := lineGermIsIso x
  let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat ℚ) x
  let L := stalkEvaluation x
  have h : L.map (pointEvaluation x) ≫ adj.counit.app Line = inv (lineGerm x) := by
    exact (adj.homEquiv (constantLine X) Line).symm_apply_apply (inv (lineGerm x))
  intro hz
  have hw := congrArg (fun m : L.obj (constantLine X) ⟶ Line => m (lineGerm x 1)) h
  have h1 : inv (lineGerm x) (lineGerm x 1) = 1 := by
    have hc := congrArg (fun m : Line ⟶ Line => m (1 : ℚ)) (IsIso.hom_inv_id (lineGerm x))
    exact hc
  change adj.counit.app Line (L.map (pointEvaluation x) (lineGerm x 1)) = _ at hw
  change L.map (pointEvaluation x) (lineGerm x 1) = 0 at hz
  rw [hz, h1] at hw
  have hzero : (adj.counit.app Line).hom 0 = 0 := map_zero (adj.counit.app Line).hom
  have h01 : (0 : ℚ) = 1 := hzero.symm.trans hw
  exact zero_ne_one h01

noncomputable def lineSupport {X : TopCat} (A : Subobject (constantLine X)) : Opens X :=
  ⟨linePoint ⁻¹' (subobjectOpens A : Set (constantLine X).presheaf.EtaleSpace),
    (subobjectOpens A).isOpen.preimage (linePointContinuous X)⟩

theorem lineSupportMonotone {X : TopCat} : Monotone (lineSupport (X := X)) :=
  fun _ _ h _ hx => subobjectOpensMonotone h hx

theorem lineSubobjectLeOfSupportLe {X : TopCat} {A B : Subobject (constantLine X)}
    (h : lineSupport A ≤ lineSupport B) : A ≤ B := by
  apply subobjectLeOfOpensLe
  intro z hz
  rcases z with ⟨x, g⟩
  let L := stalkEvaluation x
  change (∃ v : L.obj (B : Sheaves X), (L.map B.arrow).hom v = g)
  by_cases hg : g = 0
  · exact ⟨0, (map_zero (L.map B.arrow).hom).trans hg.symm⟩
  · haveI := lineGermIsIso x
    let a : ℚ := inv (lineGerm x) g
    have ha : lineGerm x a = g := by
      exact congrArg (fun m : L.obj (constantLine X) ⟶ L.obj (constantLine X) => m g)
        (IsIso.inv_hom_id (lineGerm x))
    have ha0 : a ≠ 0 := by
      intro hzero
      change (lineGerm x).hom a = g at ha
      rw [hzero, map_zero] at ha
      exact hg ha.symm
    change (∃ v : L.obj (A : Sheaves X), (L.map A.arrow).hom v = g) at hz
    obtain ⟨v, hv⟩ := hz
    have hscale : (L.map A.arrow).hom (a⁻¹ • v) = (lineGerm x).hom 1 := by
      change (lineGerm x).hom a = g at ha
      rw [map_smul, hv, ← ha]
      rw [← map_smul, smul_eq_mul, inv_mul_cancel₀ ha0]
    have hx : x ∈ lineSupport B := h ⟨a⁻¹ • v, hscale⟩
    change (∃ w : L.obj (B : Sheaves X), (L.map B.arrow).hom w = (lineGerm x).hom 1) at hx
    obtain ⟨w, hw⟩ := hx
    refine ⟨a • w, ?_⟩
    change (lineGerm x).hom a = g at ha
    rw [map_smul, hw, ← ha]
    rw [← map_smul, smul_eq_mul, mul_one]

private noncomputable def openSubobject {X : TopCat} (U : Opens X) :
    Subobject (constantLine X) :=
  kernelSubobject (Pi.lift (fun x : {x : X // x ∉ U} => pointEvaluation x.1))

theorem openSubobjectSupport {X : TopCat} (U : Opens X) :
    lineSupport (openSubobject U) = U := by
  classical
  let E := fun x : {x : X // x ∉ U} => pointEvaluation x.1
  let f := Pi.lift E
  let K := kernelSubobject f
  apply le_antisymm
  · intro x hx
    by_contra hn
    let L := stalkEvaluation x
    change (∃ v : L.obj (K : Sheaves X), L.map K.arrow v = lineGerm x 1) at hx
    obtain ⟨v, hv⟩ := hx
    have h : K.arrow ≫ pointEvaluation x = 0 := by
      change (kernelSubobject f).arrow ≫ pointEvaluation x = 0
      rw [show pointEvaluation x = f ≫ Pi.π _ ⟨x, hn⟩ by simp [f, E],
        ← Category.assoc, kernelSubobject_arrow_comp, zero_comp]
    have hz : L.map (pointEvaluation x) (lineGerm x 1) = 0 := by
      change L.map K.arrow v = lineGerm x 1 at hv
      rw [← hv, ← ConcreteCategory.comp_apply, ← L.map_comp, h, L.map_zero]
      rfl
    exact pointEvaluationNonzero x hz
  · intro x hx
    let s := lineSection U
    have hE (y : {y : X // y ∉ U}) :
        (sectionEvaluation U).map (E y) s = 0 := by
      have hzero : IsZero ((sectionEvaluation U).obj (sky y.1)) := by
        change IsZero ((skyscraperPresheaf y.1 Line).obj (op U))
        rw [skyscraperPresheaf_obj, if_neg y.2]
        exact terminalIsTerminal.isZero
      exact (ModuleCat.isZero_iff_subsingleton.mp hzero).elim _ _
    obtain ⟨t, ht⟩ := sectionKernelLift f U s (productZerosOnSection E U s hE)
    let L := stalkEvaluation x
    change ↥((kernel f).presheaf.obj (op U)) at t
    refine ⟨L.map (kernelSubobjectIso f).inv ((kernel f).presheaf.germ U x hx t), ?_⟩
    exact (kernelGermLift f U x hx t).trans
      ((congrArg (fun u => (constantLine X).presheaf.germ U x hx u) ht).trans
        (lineSectionGerm U x hx))

noncomputable def lineSubobjects (X : TopCat) : Subobject (constantLine X) ≃o Opens X where
  toEquiv := ⟨lineSupport, openSubobject,
    (fun A => le_antisymm
      (lineSubobjectLeOfSupportLe (openSubobjectSupport (lineSupport A)).le)
      (lineSubobjectLeOfSupportLe (openSubobjectSupport (lineSupport A)).symm.le)),
    openSubobjectSupport⟩
  map_rel_iff' := by
    intro A B
    exact ⟨lineSubobjectLeOfSupportLe, fun h => lineSupportMonotone h⟩

theorem rationalSheavesFailAB6 : ¬ SheafAB6 (TopCat.of ℚ) := by
  intro h
  apply rationalsFail
  intro J I U hI hU
  let e := lineSubobjects (TopCat.of ℚ)
  have h' := h _ J I (fun j i => e.symm (U j i)) hI
    (fun j => Directed.mono_comp (· ≤ ·) e.symm.monotone (hU j))
  have he := congrArg e h'
  simpa only [OrderIso.map_iInf, OrderIso.map_iSup, OrderIso.apply_symm_apply] using he

end EtaleAB6

open CategoryTheory CategoryTheory.Limits Filter Opposite Set TopCat.Presheaf TopologicalSpace

namespace EtaleAB6

open OMA.S_mo_403013

private theorem elementOfKernelFork {P M N : ModuleCat.{0} ℚ} (f : M ⟶ N) (m : P ⟶ M)
    (w : m ≫ f = 0) (h : IsLimit (KernelFork.ofι m w)) (v : M) (hv : f v = 0) :
    ∃ b : P, m b = v := by
  let c : KernelFork f := KernelFork.ofι (elementArrow v) (elementArrow_comp_zero f v hv)
  let a : ModuleCat.of ℚ ℚ ⟶ P := h.lift c
  have ha : a ≫ m = elementArrow v := h.fac c WalkingParallelPair.zero
  refine ⟨a (1 : ℚ), ?_⟩
  exact (congrArg (fun m : ModuleCat.of ℚ ℚ ⟶ M => m (1 : ℚ)) ha).trans
    (elementArrow_one v)

private theorem kernelOpensIff {X : TopCat} {F G : Sheaves X} (f : F ⟶ G)
    (z : F.presheaf.EtaleSpace) :
    z ∈ subobjectOpens (kernelSubobject f) ↔ (stalkEvaluation z.base).map f z.germ = 0 := by
  let L := stalkEvaluation z.base
  constructor
  · rintro ⟨v, hv⟩
    change L.map (kernelSubobject f).arrow v = z.germ at hv
    change L.map f z.germ = 0
    rw [← hv, ← ConcreteCategory.comp_apply, ← L.map_comp,
      kernelSubobject_arrow_comp, L.map_zero]
    rfl
  · intro h
    have hw : L.map (kernel.ι f) ≫ L.map f = 0 := by
      rw [← L.map_comp, kernel.condition, L.map_zero]
    obtain ⟨v, hv⟩ := elementOfKernelFork (L.map f) (L.map (kernel.ι f))
      hw (isLimitOfHasKernelOfPreservesLimit L f) z.germ h
    refine ⟨L.map (kernelSubobjectIso f).inv v, ?_⟩
    change L.map (kernelSubobject f).arrow (L.map (kernelSubobjectIso f).inv v) = z.germ
    rw [← ConcreteCategory.comp_apply, ← L.map_comp, kernelSubobject_arrow']
    exact hv

private theorem subobjectOpensIff {X : TopCat} {F : Sheaves X} (B : Subobject F)
    (z : F.presheaf.EtaleSpace) :
    z ∈ subobjectOpens B ↔
      (stalkEvaluation z.base).map (cokernel.π B.arrow) z.germ = 0 := by
  let L := stalkEvaluation z.base
  constructor
  · rintro ⟨v, hv⟩
    change L.map B.arrow v = z.germ at hv
    change L.map (cokernel.π B.arrow) z.germ = 0
    rw [← hv, ← ConcreteCategory.comp_apply, ← L.map_comp, cokernel.condition, L.map_zero]
    rfl
  · intro h
    have hc := Abelian.monoIsKernelOfCokernel
      (CokernelCofork.ofπ (cokernel.π B.arrow) (cokernel.condition _))
      (cokernelIsCokernel B.arrow)
    have hw : L.map B.arrow ≫ L.map (cokernel.π B.arrow) = 0 := by
      rw [← L.map_comp, cokernel.condition, L.map_zero]
    exact elementOfKernelFork (L.map (cokernel.π B.arrow)) (L.map B.arrow) hw
      (isLimitForkMapOfIsLimit' L (cokernel.condition _) hc) z.germ h

private theorem openApproximation (U : Opens ℝ) (hne : (U : Set ℝ).Nonempty) :
    ∃ (I : Type) (D : I → Opens ℝ), Nonempty I ∧ Directed (· ≤ ·) D ∧
      (⨆ i, D i) = U ∧ ∀ i, D i ≠ U := by
  classical
  choose K hK hxK hKU using fun x : U => exists_compact_subset U.isOpen x.2
  let O : U → Opens ℝ := fun x => ⟨interior (K x), isOpen_interior⟩
  let D : Finset U → Opens ℝ := fun s => ⨆ x ∈ s, O x
  have hDle (s : Finset U) : D s ≤ U :=
    iSup_le fun x => iSup_le fun _ => interior_subset.trans (hKU x)
  refine ⟨Finset U, D, ⟨∅⟩, ?_, ?_, ?_⟩
  · intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · exact iSup_le fun x => iSup_le fun hx => le_iSup_of_le x
        (le_iSup_of_le (Finset.mem_union_left t hx) le_rfl)
    · exact iSup_le fun x => iSup_le fun hx => le_iSup_of_le x
        (le_iSup_of_le (Finset.mem_union_right s hx) le_rfl)
  · apply le_antisymm (iSup_le hDle)
    intro x hx
    let y : U := ⟨x, hx⟩
    have hy : O y ≤ D {y} := le_iSup_of_le y (le_iSup_of_le (Finset.mem_singleton_self y) le_rfl)
    exact (le_iSup D {y}) (hy (hxK y))
  · intro s he
    have hc : IsCompact (⋃ y ∈ s, K y) := s.isCompact_biUnion (fun y _ => hK y)
    have hset : (⋃ y ∈ s, K y) = (U : Set ℝ) := by
      apply Subset.antisymm
      · exact iUnion₂_subset fun y _ => hKU y
      · have hs : (D s : Set ℝ) ⊆ ⋃ y ∈ s, K y := by
          simp only [D, O, Opens.coe_iSup]
          exact iUnion₂_mono (fun y _ => interior_subset (s := K y))
        exact (congrArg (fun V : Opens ℝ => (V : Set ℝ)) he) ▸ hs
    exact realOpenNoncompact U.isOpen hne (hset ▸ hc)

theorem realSheavesHaveNoFinitelyGeneratedGenerators :
    ∃ F : Sheaves (TopCat.of ℝ), ¬ IsZero F ∧
      ∀ G : Sheaves (TopCat.of ℝ), SheafFinitelyGenerated G → ∀ g : G ⟶ F, g = 0 := by
  classical
  let X := TopCat.of ℝ
  let F := constantLine X
  refine ⟨F, ?_, ?_⟩
  · intro h
    haveI := lineGermIsIso (0 : X)
    have h0 := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero F).1 h 0
    exact lineNonzero (h0.of_iso (asIso (lineGerm (0 : X))))
  · intro G hG g
    by_contra hg
    let B := imageSubobject g
    let e := lineSubobjects X
    let U : Opens ℝ := e B
    have hU : (U : Set ℝ).Nonempty := by
      by_contra h0
      have hU0 : U = ⊥ := Opens.ext (not_nonempty_iff_eq_empty.mp h0)
      have hB0 : B = ⊥ := e.injective (hU0.trans (OrderIso.map_bot e).symm)
      have hArrow (T : Subobject F) (hT : T = ⊥) : T.arrow = 0 := by
        subst T
        exact Subobject.bot_arrow
      have h := imageSubobject_arrow_comp g
      rw [hArrow B hB0, comp_zero] at h
      exact hg h.symm
    obtain ⟨I, D, hI, hD, hDU, hne⟩ := openApproximation U hU
    let A : I → Subobject F := fun i => e.symm (D i)
    have hA : Directed (· ≤ ·) A := Directed.mono_comp (· ≤ ·) e.symm.monotone hD
    have hAB : (⨆ i, A i) = B := by
      apply e.injective
      simpa only [A, OrderIso.map_iSup, OrderIso.apply_symm_apply] using hDU
    let p : (i : I) → G ⟶ cokernel (A i).arrow := fun i => g ≫ cokernel.π (A i).arrow
    let K : I → Subobject G := fun i => kernelSubobject (p i)
    have hcomp (z : G.presheaf.EtaleSpace) (i : I) :
        (stalkEvaluation z.base).map (p i) z.germ =
        (stalkEvaluation z.base).map (cokernel.π (A i).arrow)
          ((stalkEvaluation z.base).map g z.germ) := by
      let L := stalkEvaluation z.base
      let u : L.obj G := z.germ
      exact congrArg (fun m : L.obj G ⟶ L.obj (cokernel (A i).arrow) => m u)
        (L.map_comp g (cokernel.π (A i).arrow))
    have hmono (i j : I) (h : A i ≤ A j) : K i ≤ K j := by
      apply subobjectLeOfOpensLe
      intro z hz
      let L := stalkEvaluation z.base
      let y : F.presheaf.EtaleSpace := ⟨z.base, L.map g z.germ⟩
      have hy : y ∈ subobjectOpens (A i) := (subobjectOpensIff _ _).2 (by
        exact (hcomp z i).symm.trans ((kernelOpensIff (p i) z).1 hz))
      apply (kernelOpensIff (p j) z).2
      exact (hcomp z j).trans ((subobjectOpensIff _ y).1 (subobjectOpensMonotone h hy))
    have hK : Directed (· ≤ ·) K := fun i j => by
      obtain ⟨k, hi, hj⟩ := hA i j
      exact ⟨k, hmono i k hi, hmono j k hj⟩
    have htop : (⨆ i, K i) = ⊤ := by
      apply top_unique
      apply subobjectLeOfOpensLe
      intro z _
      let L := stalkEvaluation z.base
      let y : F.presheaf.EtaleSpace := ⟨z.base, L.map g z.germ⟩
      have hy : y ∈ subobjectOpens B := by
        refine ⟨L.map (factorThruImageSubobject g) z.germ, ?_⟩
        let u : L.obj G := z.germ
        have hmap : L.map (factorThruImageSubobject g) ≫ L.map B.arrow = L.map g := by
          rw [← L.map_comp]
          exact congrArg L.map (imageSubobject_arrow_comp g)
        exact congrArg (fun m : L.obj G ⟶ L.obj F => m u) hmap
      letI := hI
      rw [← hAB, subobjectOpensDirectedSup A hA, Opens.mem_iSup] at hy
      obtain ⟨i, hi⟩ := hy
      apply subobjectOpensMonotone (le_iSup K i)
      apply (kernelOpensIff (p i) z).2
      exact (hcomp z i).trans ((subobjectOpensIff _ y).1 hi)
    obtain ⟨i, hi⟩ := hG I K hI hK htop
    have hzero : p i = 0 := by
      have hc := kernelSubobject_arrow_comp (p i)
      change (K i).arrow ≫ p i = 0 at hc
      apply (cancel_epi (⊤ : Subobject G).arrow).1
      rw [← Subobject.ofLE_arrow hi.ge, Category.assoc, hc, comp_zero]
      simp
    have hle : B ≤ A i := imageSubobject_le g
      (Abelian.monoLift (A i).arrow g hzero) (by simp)
    exact hne i ((le_iSup D i).trans_eq hDU |>.antisymm
      (by simpa only [A, OrderIso.apply_symm_apply] using e.monotone hle))

end EtaleAB6

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace EtaleAB6

open OMA.S_mo_403013

private theorem simpleSubquotientsOfT1 (X : TopCat) [T1Space X] : HasSimpleSubquotients X := by
  intro F hF
  obtain ⟨S, p, hS, hE⟩ := simpleQuotients X F hF
  letI : Epi p := hE
  exact ⟨⊤, S, (⊤ : Subobject F).arrow ≫ p, hS, epi_comp _ _⟩

private theorem realSheavesNotLocallyFG : ¬ SheafLocallyFinitelyGenerated (TopCat.of ℝ) := by
  rintro ⟨I, G, hfg, hgenerates⟩
  obtain ⟨F, hF, hvanishes⟩ := realSheavesHaveNoFinitelyGeneratedGenerators
  have hn : 𝟙 F ≠ 0 := fun h => hF ((IsZero.iff_id_eq_zero F).2 h)
  obtain ⟨i, a, ha⟩ := hgenerates (𝟙 F) hn
  exact ha (by rw [hvanishes (G i) (hfg i) a, zero_comp])

theorem twoExamples :
    (IsGrothendieckAbelian.{0} (Sheaves (TopCat.of ℚ)) ∧
      HasSimpleSubquotients (TopCat.of ℚ) ∧ ¬ SheafAB6 (TopCat.of ℚ)) ∧
    (IsGrothendieckAbelian.{0} (Sheaves (TopCat.of ℝ)) ∧
      HasSimpleSubquotients (TopCat.of ℝ) ∧ SheafAB6 (TopCat.of ℝ) ∧
      ¬ SheafLocallyFinitelyGenerated (TopCat.of ℝ)) :=
  ⟨⟨inferInstance, simpleSubquotientsOfT1 _, rationalSheavesFailAB6⟩,
    ⟨inferInstance, simpleSubquotientsOfT1 _, locallyCompactSheafAB6 _,
      realSheavesNotLocallyFG⟩⟩

end EtaleAB6

theorem OMA.solution : type_of% @OMA.S_mo_403013.main :=
  EtaleAB6.twoExamples
