import OMAStatements.S_mo_372702
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

open CategoryTheory TopologicalSpace Opposite TopCat

namespace OMA.P_mo_372702

private noncomputable def pushforwardZeroExtendWithSpec
    (X : Type) [t : TopologicalSpace X]
    (G : (OMA.S_mo_372702.discreteSpace X).Sheaf AddCommGrpCat.{0})
    (U : Opens (@TopCat.of X t)) :
    { j : ToType (((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (OMA.S_mo_372702.discreteIncl X)).obj G).1.obj (op U)) →+
      ToType (((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (OMA.S_mo_372702.discreteIncl X)).obj G).1.obj (op ⊤)) //
      ∀ x, ((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (OMA.S_mo_372702.discreteIncl X)).obj G).1.map (homOfLE (le_top : U ≤ ⊤)).op
          (j x) = x } :=
  let i := OMA.S_mo_372702.discreteIncl X
  let U' : Opens (OMA.S_mo_372702.discreteSpace X) := (Opens.map i).obj U
  let V' : Opens (OMA.S_mo_372702.discreteSpace X) := ⟨U'.carrierᶜ, trivial⟩
  let cov : Bool → Opens (OMA.S_mo_372702.discreteSpace X) := fun b => if b then U' else V'
  let iUV : ∀ b : Bool, cov b ⟶ ⊤ := fun _ => homOfLE le_top
  have hcover : (⊤ : Opens (OMA.S_mo_372702.discreteSpace X)) ≤ iSup cov := by
    intro x _
    rw [Opens.mem_iSup]
    by_cases hx : x ∈ U'.carrier
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  let sf : ToType (G.1.obj (op U')) → ∀ b : Bool, ToType (G.1.obj (op (cov b))) :=
    fun x b => match b with
      | true => x
      | false => 0
  have hcompat : ∀ x, TopCat.Presheaf.IsCompatible G.1 cov (sf x) := by
    intro x b₁ b₂
    cases b₁ <;> cases b₂
    · rfl
    · refine G.eq_of_locally_eq' (V := cov false ⊓ cov true) Empty.elim (fun e => e.elim)
        (fun y hy => False.elim (hy.1 hy.2)) _ _ (fun e => e.elim)
    · refine G.eq_of_locally_eq' (V := cov true ⊓ cov false) Empty.elim (fun e => e.elim)
        (fun y hy => False.elim (hy.2 hy.1)) _ _ (fun e => e.elim)
    · rfl
  let glue : ToType (G.1.obj (op U')) → ToType (G.1.obj (op ⊤)) :=
    fun x => Classical.choose (G.existsUnique_gluing' cov ⊤ iUV hcover (sf x) (hcompat x))
  have hglue_spec : ∀ x b, G.1.map (iUV b).op (glue x) = sf x b :=
    fun x => (Classical.choose_spec (G.existsUnique_gluing' cov ⊤ iUV hcover (sf x) (hcompat x))).1
  have hglue_uniq : ∀ x (t' : ToType (G.1.obj (op ⊤))),
      (∀ b, G.1.map (iUV b).op t' = sf x b) → t' = glue x :=
    fun x => (Classical.choose_spec (G.existsUnique_gluing' cov ⊤ iUV hcover (sf x) (hcompat x))).2
  ⟨{ toFun := glue
     map_zero' := by
       symm
       apply hglue_uniq 0 0
       intro b
       cases b <;> simp [sf]
     map_add' := fun x y => by
       symm
       apply hglue_uniq (x + y) (glue x + glue y)
       intro b
       rw [map_add, hglue_spec x b, hglue_spec y b]
       (cases b <;> simp [sf]); rfl },
   fun x => hglue_spec x true⟩

private lemma retract_of_pushforward_split
    (X : Type) [t : TopologicalSpace X]
    (F : (@TopCat.of X t).Sheaf AddCommGrpCat.{0})
    (G : (OMA.S_mo_372702.discreteSpace X).Sheaf AddCommGrpCat.{0})
    (s : F ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (OMA.S_mo_372702.discreteIncl X)).obj G)
    (r : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (OMA.S_mo_372702.discreteIncl X)).obj G ⟶ F)
    (hsr : s ≫ r = 𝟙 F)
    (U : Opens (@TopCat.of X t)) :
    ∃ σ : ToType (F.1.obj (op U)) →+ ToType (F.1.obj (op ⊤)),
      ∀ y : ToType (F.1.obj (op U)),
        F.1.map (homOfLE (le_top : U ≤ ⊤)).op (σ y) = y := by
  let j := (pushforwardZeroExtendWithSpec X G U).1
  refine ⟨(r.1.app (op ⊤)).hom.comp (j.comp (s.1.app (op U)).hom), fun y => ?_⟩
  dsimp only [AddMonoidHom.comp_apply]
  change F.1.map (homOfLE (le_top : U ≤ ⊤)).op (r.1.app (op ⊤) (j (s.1.app (op U) y))) = y
  have hnat : F.1.map (homOfLE (le_top : U ≤ ⊤)).op (r.1.app (op ⊤) (j (s.1.app (op U) y))) =
      r.1.app (op U) (((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (OMA.S_mo_372702.discreteIncl X)).obj G).1.map (homOfLE (le_top : U ≤ ⊤)).op
        (j (s.1.app (op U) y))) := by
    rw [← ConcreteCategory.comp_apply, ← r.1.naturality, ConcreteCategory.comp_apply]
  rw [hnat, (pushforwardZeroExtendWithSpec X G U).2]
  have hcomp : r.1.app (op U) (s.1.app (op U) y) = (s ≫ r).1.app (op U) y := rfl
  rw [hcomp, hsr]
  rfl

private lemma retract_of_pushforward_isFlasque
    (X : Type) [t : TopologicalSpace X]
    (F : (@TopCat.of X t).Sheaf AddCommGrpCat.{0})
    (G : (OMA.S_mo_372702.discreteSpace X).Sheaf AddCommGrpCat.{0})
    (s : F ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (OMA.S_mo_372702.discreteIncl X)).obj G)
    (r : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (OMA.S_mo_372702.discreteIncl X)).obj G ⟶ F)
    (hsr : s ≫ r = 𝟙 F) :
    OMA.S_mo_372702.IsFlasque F := by
  intro U y
  obtain ⟨σ, hσ⟩ := retract_of_pushforward_split X F G s r hsr U
  exact ⟨σ y, hσ y⟩

private inductive SierpBool : Type
  | ff
  | tt
  deriving DecidableEq

private instance instTopSierpBool : TopologicalSpace SierpBool where
  IsOpen s := s = ∅ ∨ s = {SierpBool.tt} ∨ s = Set.univ
  isOpen_univ := Or.inr (Or.inr rfl)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp
  isOpen_sUnion S hS := by
    by_cases hfalse : SierpBool.ff ∈ ⋃₀ S
    · obtain ⟨s, hs, hfs⟩ := hfalse
      rcases hS s hs with rfl | rfl | rfl
      · exact False.elim hfs
      · simp at hfs
      · right; right
        ext b
        exact ⟨fun _ => trivial, fun _ => ⟨Set.univ, hs, trivial⟩⟩
    · by_cases htrue : SierpBool.tt ∈ ⋃₀ S
      · right; left
        ext b
        cases b
        · simp [hfalse]
        · simp [htrue]
      · left
        ext b
        cases b
        · simp [hfalse]
        · simp [htrue]

open Classical in
private noncomputable def sierpCount (U : Opens (TopCat.of SierpBool)) : ℕ :=
  if SierpBool.ff ∈ (U : Set SierpBool) then 4 else
    if SierpBool.tt ∈ (U : Set SierpBool) then 2 else 1

private lemma sierpCount_dvd {U V : Opens (TopCat.of SierpBool)} (h : U ≤ V) :
    sierpCount U ∣ sierpCount V := by
  classical
  dsimp [sierpCount]
  by_cases hUf : SierpBool.ff ∈ (U : Set SierpBool)
  · have hVf : SierpBool.ff ∈ (V : Set SierpBool) := h hUf
    rw [if_pos hUf, if_pos hVf]
  · rw [if_neg hUf]
    by_cases hUt : SierpBool.tt ∈ (U : Set SierpBool)
    · have hVt : SierpBool.tt ∈ (V : Set SierpBool) := h hUt
      rw [if_pos hUt]
      by_cases hVf : SierpBool.ff ∈ (V : Set SierpBool)
      · rw [if_pos hVf]
        decide
      · rw [if_neg hVf, if_pos hVt]
    · rw [if_neg hUt]
      exact one_dvd _

private noncomputable def sierpPresheaf :
    (TopCat.of SierpBool).Presheaf AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (ZMod (sierpCount U.unop))
  map f := AddCommGrpCat.ofHom (ZMod.castHom (sierpCount_dvd (leOfHom f.unop)) _).toAddMonoidHom
  map_id U := by
    apply AddCommGrpCat.hom_ext
    ext x
    exact congrArg (fun φ : _ →+* _ => φ x) ZMod.castHom_self
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    ext x
    exact congrArg (fun φ : _ →+* _ => φ x)
      (ZMod.castHom_comp (sierpCount_dvd (leOfHom g.unop))
        (sierpCount_dvd (leOfHom f.unop))).symm

private lemma sierpCover_exists_superset
    (ι : Type) (U : ι → Opens (TopCat.of SierpBool)) :
    iSup U = ⊥ ∨ ∃ i₀ : ι, iSup U ≤ U i₀ := by
  by_cases hf : SierpBool.ff ∈ iSup U
  · rw [Opens.mem_iSup] at hf
    obtain ⟨i₀, hi₀⟩ := hf
    right
    refine ⟨i₀, fun b _ => ?_⟩
    have hi₀' : SierpBool.ff ∈ (U i₀).carrier := hi₀
    rcases (U i₀).2 with h0 | h1 | h2
    · rw [h0] at hi₀'
      exact False.elim hi₀'
    · rw [h1] at hi₀'
      simp at hi₀'
    · change b ∈ (U i₀).carrier
      rw [h2]
      trivial
  · by_cases ht : SierpBool.tt ∈ iSup U
    · rw [Opens.mem_iSup] at ht
      obtain ⟨i₀, hi₀⟩ := ht
      right
      refine ⟨i₀, fun b hb => ?_⟩
      cases b
      · exact False.elim (hf hb)
      · exact hi₀
    · left
      ext b
      cases b
      · simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        exact hf
      · simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        exact ht

private lemma sierpIsSheaf : sierpPresheaf.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcompat
  rcases sierpCover_exists_superset ι U with hbot | ⟨i₀, hi₀⟩
  · have hsub : Subsingleton (ToType (sierpPresheaf.obj (op (iSup U)))) := by
      have hcnt : sierpCount (iSup U) = 1 := by
        classical
        have hf : SierpBool.ff ∉ ((iSup U : Opens (TopCat.of SierpBool)) : Set SierpBool) := by
          rw [hbot]
          exact Set.notMem_empty _
        have ht : SierpBool.tt ∉ ((iSup U : Opens (TopCat.of SierpBool)) : Set SierpBool) := by
          rw [hbot]
          exact Set.notMem_empty _
        dsimp [sierpCount]
        rw [if_neg hf, if_neg ht]
      change Subsingleton (ZMod (sierpCount (iSup U)))
      rw [hcnt]
      infer_instance
    refine ⟨0, fun i => ?_, fun s' _ => Subsingleton.elim _ _⟩
    have hUi : U i = ⊥ := le_antisymm ((le_iSup U i).trans hbot.le) bot_le
    have hsubi : Subsingleton (ToType (sierpPresheaf.obj (op (U i)))) := by
      have hcnt : sierpCount (U i) = 1 := by
        classical
        dsimp [sierpCount]
        rw [hUi]
        simp
      change Subsingleton (ZMod (sierpCount (U i)))
      rw [hcnt]
      infer_instance
    exact Subsingleton.elim _ _
  · refine ⟨sierpPresheaf.map (homOfLE hi₀).op (sf i₀), fun i => ?_, fun s' hs' => ?_⟩
    · have hc := hcompat i i₀
      have hle1 : U i ≤ iSup U := le_iSup U i
      have hle2 : U i ≤ U i₀ := hle1.trans hi₀
      have heq_inf : U i ⊓ U i₀ = U i := inf_eq_left.mpr hle2
      have hc' := congrArg (sierpPresheaf.map (eqToHom heq_inf.symm).op) hc
      have hlhs : sierpPresheaf.map (eqToHom heq_inf.symm).op
          (sierpPresheaf.map (Opens.infLELeft (U i) (U i₀)).op (sf i)) = sf i := by
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
        have hcomp : (Opens.infLELeft (U i) (U i₀)).op ≫ (eqToHom heq_inf.symm).op =
            𝟙 (op (U i)) := by
          rw [← op_comp, ← op_id]
          congr 1
        rw [hcomp, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
      have hrhs : sierpPresheaf.map (eqToHom heq_inf.symm).op
          (sierpPresheaf.map (Opens.infLERight (U i) (U i₀)).op (sf i₀)) =
          sierpPresheaf.map (Opens.leSupr U i).op
            (sierpPresheaf.map (homOfLE hi₀).op (sf i₀)) := by
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        congr 2
      rw [hlhs, hrhs] at hc'
      exact hc'.symm
    · have h0 := hs' i₀
      have hcomp := congrArg (sierpPresheaf.map (homOfLE hi₀).op) h0
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp] at hcomp
      have hid : (Opens.leSupr U i₀).op ≫ (homOfLE hi₀).op = 𝟙 (op (iSup U)) := by
        rw [← op_comp, ← op_id]
        congr 1
      rw [hid, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hcomp
      exact hcomp

private noncomputable def sierpSheaf : (TopCat.of SierpBool).Sheaf AddCommGrpCat.{0} :=
  ⟨sierpPresheaf, sierpIsSheaf⟩

private lemma sierpSheaf_isFlasque : OMA.S_mo_372702.IsFlasque sierpSheaf := by
  intro U y
  change y ∈ Set.range (ZMod.castHom (sierpCount_dvd (le_top : U ≤ ⊤)) (ZMod (sierpCount U)))
  exact ZMod.castHom_surjective (sierpCount_dvd (le_top : U ≤ ⊤)) y

private lemma zmod_no_section_aux (m n : ℕ) (hm : m = 4) (hn : n = 2)
    (hdvd : n ∣ m) (σ : ZMod n →+ ZMod m)
    (hσ : ∀ y : ZMod n, (ZMod.castHom hdvd (ZMod n)) (σ y) = y) : False := by
  subst hm hn
  have hx_two : σ 1 + σ 1 = 0 := by
    rw [← map_add]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, map_zero]
  have hzero : ZMod.castHom hdvd (ZMod 2) (σ 1) = 0 :=
    (by decide : ∀ z : ZMod 4, z + z = 0 →
      ZMod.castHom (Nat.dvd_of_mod_eq_zero rfl) (ZMod 2) z = 0) (σ 1) hx_two
  have h1 := hσ 1
  rw [hzero] at h1
  exact absurd h1 (by decide)

private lemma sierpSheaf_no_retraction :
    ¬ ∃ ρ : (TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (OMA.S_mo_372702.discreteIncl SierpBool)).obj
          ((TopCat.Sheaf.pullback AddCommGrpCat.{0}
            (OMA.S_mo_372702.discreteIncl SierpBool)).obj sierpSheaf) ⟶ sierpSheaf,
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
        (OMA.S_mo_372702.discreteIncl SierpBool)).unit.app sierpSheaf ≫ ρ = 𝟙 sierpSheaf := by
  rintro ⟨ρ, hρ⟩
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
    (OMA.S_mo_372702.discreteIncl SierpBool)
  let Utrue : Opens (TopCat.of SierpBool) := ⟨{SierpBool.tt}, Or.inr (Or.inl rfl)⟩
  obtain ⟨σ, hσ⟩ := retract_of_pushforward_split SierpBool sierpSheaf _
    (adj.unit.app sierpSheaf) ρ hρ Utrue
  have hcnt_top : sierpCount (⊤ : Opens (TopCat.of SierpBool)) = 4 := by
    classical
    dsimp [sierpCount]
    simp
  have hcnt_true : sierpCount Utrue = 2 := by
    classical
    have hff : SierpBool.ff ∉ (Utrue : Set SierpBool) := by
      change SierpBool.ff ∉ ({SierpBool.tt} : Set SierpBool)
      simp
    have htt : SierpBool.tt ∈ (Utrue : Set SierpBool) := by
      change SierpBool.tt ∈ ({SierpBool.tt} : Set SierpBool)
      simp
    dsimp [sierpCount]
    rw [if_neg hff, if_pos htt]
  exact zmod_no_section_aux (sierpCount (⊤ : Opens (TopCat.of SierpBool))) (sierpCount Utrue)
    hcnt_top hcnt_true (sierpCount_dvd (le_top : Utrue ≤ ⊤)) σ hσ

end OMA.P_mo_372702

theorem OMA.solution : type_of% @OMA.S_mo_372702.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X t F ⟨ρ, hρ⟩
    exact OMA.P_mo_372702.retract_of_pushforward_isFlasque X F _
      ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
        (OMA.S_mo_372702.discreteIncl X)).unit.app F) ρ hρ
  · exact ⟨OMA.P_mo_372702.SierpBool, OMA.P_mo_372702.instTopSierpBool,
      OMA.P_mo_372702.sierpSheaf,
      OMA.P_mo_372702.sierpSheaf_isFlasque, OMA.P_mo_372702.sierpSheaf_no_retraction⟩
  · intro X t F
    let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
      (OMA.S_mo_372702.discreteIncl X)
    constructor
    · rintro ⟨ρ, hρ⟩
      exact ⟨_, adj.unit.app F, ρ, hρ⟩
    · rintro ⟨G, s, r, hsr⟩
      let f := (adj.homEquiv F G).symm s
      refine ⟨(TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (OMA.S_mo_372702.discreteIncl X)).map f ≫ r, ?_⟩
      have hfac : adj.unit.app F ≫
          (TopCat.Sheaf.pushforward AddCommGrpCat.{0}
            (OMA.S_mo_372702.discreteIncl X)).map f = s := by
        dsimp [adj]
        rw [← Adjunction.homEquiv_unit]
        exact (adj.homEquiv F G).apply_symm_apply s
      rw [← Category.assoc, hfac, hsr]
