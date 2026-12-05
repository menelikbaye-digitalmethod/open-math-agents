import OMAStatements.S_mo_238831

open CategoryTheory TopologicalSpace Opposite

namespace OMA.P_mo_238831

open OMA.S_mo_238831

section Helpers

variable {X : Type} [TopologicalSpace X]
variable {F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)}

private noncomputable def toOver (U : Opens (TopCat.of X)) (φ : F ⟶ F) :
    (CategoryTheory.sheafHom F F).1.obj (op U) :=
  ((Opens.grothendieckTopology (TopCat.of X)).overPullback AddCommGrpCat.{0} U).map φ

private lemma sheafHom_ext {U : Opens (TopCat.of X)}
    {s₁ s₂ : (CategoryTheory.sheafHom F F).1.obj (op U)}
    (h : ∀ (V : Opens (TopCat.of X)) (hVU : V ≤ U),
      s₁.hom.app (op (Over.mk (homOfLE hVU))) = s₂.hom.app (op (Over.mk (homOfLE hVU)))) :
    s₁ = s₂ := by
  apply CategoryTheory.Sheaf.homEquiv.injective
  apply NatTrans.ext
  funext ⟨⟨V, ⟨⟨⟩⟩, hVU⟩⟩
  exact h V hVU.le

private lemma sheafHom_map_toOver {U W : Opens (TopCat.of X)} (hWU : W ≤ U) (φ : F ⟶ F) :
    (CategoryTheory.sheafHom F F).1.map (homOfLE hWU).op (toOver U φ) = toOver W φ :=
  sheafHom_ext fun _ _ => rfl

private noncomputable def fromTop (t : (CategoryTheory.sheafHom F F).1.obj (op ⊤)) : F ⟶ F :=
  ⟨{ app := fun V => t.hom.app (op (Over.mk (homOfLE (le_top : V.unop ≤ ⊤))))
     naturality := fun {V W} f => by
       have hnat := t.hom.naturality (Over.homMk f.unop (by rfl) :
         Over.mk (homOfLE (le_top : W.unop ≤ ⊤)) ⟶ Over.mk (homOfLE (le_top : V.unop ≤ ⊤))).op
       exact hnat }⟩

private lemma toOver_fromTop (t : (CategoryTheory.sheafHom F F).1.obj (op ⊤)) :
    toOver ⊤ (fromTop t) = t :=
  sheafHom_ext fun _ _ => rfl

private lemma agreesOn_iff_toOver_eq {φ ψ : F ⟶ F} {U : Opens (TopCat.of X)} :
    AgreesOn φ ψ U ↔ toOver U φ = toOver U ψ := by
  constructor
  · intro h
    exact sheafHom_ext fun V hVU => h V hVU
  · intro h V hVU
    have h' := congrArg (fun α => α.hom.app (op (Over.mk (homOfLE hVU)))) h
    exact h'

private lemma agreesOn_refl (φ : F ⟶ F) (U : Opens (TopCat.of X)) : AgreesOn φ φ U :=
  fun _ _ => rfl

private lemma agreesOn_symm {φ ψ : F ⟶ F} {U : Opens (TopCat.of X)}
    (h : AgreesOn φ ψ U) : AgreesOn ψ φ U :=
  fun V hVU => (h V hVU).symm

private lemma agreesOn_trans {φ ψ χ : F ⟶ F} {U : Opens (TopCat.of X)}
    (h1 : AgreesOn φ ψ U) (h2 : AgreesOn ψ χ U) : AgreesOn φ χ U :=
  fun V hVU => (h1 V hVU).trans (h2 V hVU)

private lemma agreesOn_mono {φ ψ : F ⟶ F} {U W : Opens (TopCat.of X)}
    (hWU : W ≤ U) (h : AgreesOn φ ψ U) : AgreesOn φ ψ W :=
  fun V hVW => h V (hVW.trans hWU)

private lemma agreesOn_add {φ₁ φ₂ ψ₁ ψ₂ : F ⟶ F} {U : Opens (TopCat.of X)}
    (h1 : AgreesOn φ₁ ψ₁ U) (h2 : AgreesOn φ₂ ψ₂ U) :
    AgreesOn (φ₁ + φ₂) (ψ₁ + ψ₂) U := by
  intro V hVU
  change φ₁.hom.app (op V) + φ₂.hom.app (op V) = ψ₁.hom.app (op V) + ψ₂.hom.app (op V)
  rw [h1 V hVU, h2 V hVU]

private lemma agreesOn_sub {φ₁ φ₂ ψ₁ ψ₂ : F ⟶ F} {U : Opens (TopCat.of X)}
    (h1 : AgreesOn φ₁ ψ₁ U) (h2 : AgreesOn φ₂ ψ₂ U) :
    AgreesOn (φ₁ - φ₂) (ψ₁ - ψ₂) U := by
  intro V hVU
  change φ₁.hom.app (op V) - φ₂.hom.app (op V) = ψ₁.hom.app (op V) - ψ₂.hom.app (op V)
  rw [h1 V hVU, h2 V hVU]

private lemma agreesOn_comp {φ₁ φ₂ ψ₁ ψ₂ : F ⟶ F} {U : Opens (TopCat.of X)}
    (h1 : AgreesOn φ₁ ψ₁ U) (h2 : AgreesOn φ₂ ψ₂ U) :
    AgreesOn (φ₁ ≫ φ₂) (ψ₁ ≫ ψ₂) U := by
  intro V hVU
  change φ₁.hom.app (op V) ≫ φ₂.hom.app (op V) = ψ₁.hom.app (op V) ≫ ψ₂.hom.app (op V)
  rw [h1 V hVU, h2 V hVU]

private lemma agreesOn_sum {α : Type*} (S : Finset α)
    (φ ψ : α → (F ⟶ F)) (U : Opens (TopCat.of X))
    (h : ∀ a ∈ S, AgreesOn (φ a) (ψ a) U) :
    AgreesOn (∑ a ∈ S, φ a) (∑ a ∈ S, ψ a) U := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp [agreesOn_refl]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact agreesOn_add (h a (Finset.mem_insert_self a s))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma eq_of_agreesOn_top {φ ψ : F ⟶ F} (h : AgreesOn φ ψ ⊤) : φ = ψ := by
  apply CategoryTheory.Sheaf.homEquiv.injective
  apply NatTrans.ext
  funext V
  exact h V.unop le_top

private lemma agreesOn_of_cover {α : Type*} (U : α → Opens (TopCat.of X))
    (V : Opens (TopCat.of X)) (hcov : V ≤ iSup U)
    {φ ψ : F ⟶ F} (h : ∀ a, AgreesOn φ ψ (V ⊓ U a)) :
    AgreesOn φ ψ V := by
  intro W hWV
  ext s
  refine TopCat.Sheaf.eq_of_locally_eq' F (fun a => W ⊓ U a) W
    (fun a => homOfLE inf_le_left) ?_ _ _ ?_
  · intro x hx
    have hxU : x ∈ (iSup U : Opens (TopCat.of X)) := hcov (hWV hx)
    rw [Opens.mem_iSup] at hxU
    obtain ⟨a, hxa⟩ := hxU
    rw [Opens.mem_iSup]
    exact ⟨a, hx, hxa⟩
  · intro a
    have hnat1 := ConcreteCategory.congr_hom
      (φ.hom.naturality (homOfLE (inf_le_left : W ⊓ U a ≤ W)).op) s
    have hnat2 := ConcreteCategory.congr_hom
      (ψ.hom.naturality (homOfLE (inf_le_left : W ⊓ U a ≤ W)).op) s
    dsimp at hnat1 hnat2
    rw [← hnat1, ← hnat2]
    have hle : W ⊓ U a ≤ V ⊓ U a := inf_le_inf_right (U a) hWV
    exact ConcreteCategory.congr_hom (h a (W ⊓ U a) hle) _

private lemma subsingleton_sheafHom_bot :
    Subsingleton ((CategoryTheory.sheafHom F F).1.obj (op ⊥)) := by
  constructor
  intro s₁ s₂
  refine TopCat.Sheaf.eq_of_locally_eq' (CategoryTheory.sheafHom F F)
    (fun e : Empty => e.elim) ⊥ (fun e : Empty => e.elim) ?_ s₁ s₂ (fun e => e.elim)
  intro x hx
  exact False.elim hx

private lemma glue_two_sheafHom (U₁ U₂ : Opens (TopCat.of X))
    (s₁ : (CategoryTheory.sheafHom F F).1.obj (op U₁))
    (s₂ : (CategoryTheory.sheafHom F F).1.obj (op U₂))
    (hcompat : (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op s₁ =
      (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op s₂) :
    ∃ s : (CategoryTheory.sheafHom F F).1.obj (op (U₁ ⊔ U₂)),
      (CategoryTheory.sheafHom F F).1.map (homOfLE le_sup_left).op s = s₁ ∧
      (CategoryTheory.sheafHom F F).1.map (homOfLE le_sup_right).op s = s₂ := by
  let U : Bool → Opens (TopCat.of X) := fun b => if b then U₁ else U₂
  let sf : ∀ b : Bool, (CategoryTheory.sheafHom F F).1.obj (op (U b)) :=
    fun b => match b with | true => s₁ | false => s₂
  have hcp : TopCat.Presheaf.IsCompatible (CategoryTheory.sheafHom F F).1 U sf := by
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · rfl
    · apply sheafHom_ext
      intro V hV
      have hV' : V ≤ U₁ ⊓ U₂ := le_inf (hV.trans inf_le_right) (hV.trans inf_le_left)
      exact (congrArg (fun α => α.hom.app (op (Over.mk (homOfLE hV')))) hcompat).symm
    · exact hcompat
    · rfl
  have hcov : U₁ ⊔ U₂ ≤ iSup U := by
    refine sup_le ?_ ?_
    · exact le_iSup U true
    · exact le_iSup U false
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' (CategoryTheory.sheafHom F F)
    U (U₁ ⊔ U₂) (fun b => match b with | true => homOfLE le_sup_left | false => homOfLE le_sup_right)
    hcov sf hcp
  exact ⟨s, hs true, hs false⟩

private lemma glue_globalEnd {α : Type*} (U : α → Opens (TopCat.of X))
    (hcov : (⋃ a, (U a : Set X)) = Set.univ)
    (φ : α → (F ⟶ F))
    (hcompat : ∀ a b, AgreesOn (φ a) (φ b) (U a ⊓ U b)) :
    ∃ ψ : F ⟶ F, ∀ a, AgreesOn ψ (φ a) (U a) := by
  let sf : ∀ a : α, (CategoryTheory.sheafHom F F).1.obj (op (U a)) :=
    fun a => toOver (U a) (φ a)
  have hcp : TopCat.Presheaf.IsCompatible (CategoryTheory.sheafHom F F).1 U sf := by
    intro a b
    exact sheafHom_ext fun V hV => hcompat a b V hV
  have htop : (⊤ : Opens (TopCat.of X)) ≤ iSup U := by
    intro x _
    have hx : x ∈ (⋃ a, (U a : Set X)) := hcov.symm ▸ Set.mem_univ x
    rw [Set.mem_iUnion] at hx
    rw [Opens.mem_iSup]
    exact hx
  obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' (CategoryTheory.sheafHom F F)
    U ⊤ (fun a => homOfLE le_top) htop sf hcp
  refine ⟨fromTop t, fun a => ?_⟩
  rw [agreesOn_iff_toOver_eq]
  have h1 := ht a
  rw [← toOver_fromTop t, sheafHom_map_toOver] at h1
  exact h1

private lemma isClosed_endSupport (φ : F ⟶ F) : IsClosed (endSupport φ) := by
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_compl_iff, endSupport, Set.mem_ofPred_eq, not_forall, not_not] at hx
  obtain ⟨V, hxV, hV⟩ := hx
  refine Filter.mem_of_superset (V.2.mem_nhds hxV) ?_
  intro y hy
  simp only [Set.mem_compl_iff, endSupport, Set.mem_ofPred_eq, not_forall, not_not]
  exact ⟨V, hy, hV⟩

private lemma agreesOn_zero_compl_endSupport (φ : F ⟶ F) :
    AgreesOn φ 0 ⟨(endSupport φ)ᶜ, (isClosed_endSupport φ).isOpen_compl⟩ := by
  let O : Opens (TopCat.of X) := ⟨(endSupport φ)ᶜ, (isClosed_endSupport φ).isOpen_compl⟩
  have hex : ∀ x : (O : Set X), ∃ V : Opens (TopCat.of X), x.1 ∈ (V : Set X) ∧ AgreesOn φ 0 V := by
    intro ⟨x, hx⟩
    simp only [O, Opens.coe_mk, Set.mem_compl_iff, endSupport, Set.mem_ofPred_eq,
      not_forall, not_not] at hx
    obtain ⟨V, hxV, hV⟩ := hx
    exact ⟨V, hxV, hV⟩
  choose V hxV hV using hex
  refine agreesOn_of_cover V O ?_ ?_
  · intro x hx
    rw [Opens.mem_iSup]
    exact ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  · intro x
    exact agreesOn_mono inf_le_right (hV x)

private lemma endSupport_subset_compl_of_agreesOn_zero {φ : F ⟶ F} {V : Opens (TopCat.of X)}
    (h : AgreesOn φ 0 V) : endSupport φ ⊆ (V : Set X)ᶜ := by
  intro x hx hxV
  exact hx V hxV h

end Helpers

section DirectionAB

private lemma soft_imp_sep
    {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X))
    (hsoft : IsSoft (CategoryTheory.sheafHom F F)) :
    HasSeparationEndomorphisms F := by
  intro A B hA hB hAB
  obtain ⟨U₀set, V₀set, hU₀o, hV₀o, hAU₀, hBV₀, hdisj⟩ := normal_separation hA hB hAB
  let U₀ : Opens (TopCat.of X) := ⟨U₀set, hU₀o⟩
  let V₀ : Opens (TopCat.of X) := ⟨V₀set, hV₀o⟩
  have hinf : U₀ ⊓ V₀ = ⊥ := by
    ext x
    simp only [Opens.coe_inf, Opens.coe_bot, Set.mem_inter_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hxU hxV
    exact Set.disjoint_left.mp hdisj hxU hxV
  have hcompat :
      (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_left : U₀ ⊓ V₀ ≤ U₀)).op
        (toOver U₀ (𝟙 F)) =
      (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_right : U₀ ⊓ V₀ ≤ V₀)).op
        (toOver V₀ 0) := by
    have : Subsingleton ((CategoryTheory.sheafHom F F).1.obj (op (U₀ ⊓ V₀))) := by
      rw [hinf]
      exact subsingleton_sheafHom_bot
    exact Subsingleton.elim _ _
  obtain ⟨s, hs1, hs2⟩ := glue_two_sheafHom U₀ V₀ (toOver U₀ (𝟙 F)) (toOver V₀ 0) hcompat
  have hABsub : A ∪ B ⊆ ((U₀ ⊔ V₀ : Opens (TopCat.of X)) : Set X) :=
    Set.union_subset (hAU₀.trans Set.subset_union_left) (hBV₀.trans Set.subset_union_right)
  obtain ⟨t, W, hWU, hABW, htW⟩ := hsoft (A ∪ B) (hA.union hB) (U₀ ⊔ V₀) hABsub s
  refine ⟨fromTop t, W ⊓ U₀, W ⊓ V₀, ?_, ?_, ?_, ?_⟩
  · exact Set.subset_inter (Set.subset_union_left.trans hABW) hAU₀
  · exact Set.subset_inter (Set.subset_union_right.trans hABW) hBV₀
  · rw [agreesOn_iff_toOver_eq]
    have h1 : (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_left : W ⊓ U₀ ≤ W)).op
        ((CategoryTheory.sheafHom F F).1.map (homOfLE (le_top : W ≤ ⊤)).op t) =
      (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_left : W ⊓ U₀ ≤ W)).op
        ((CategoryTheory.sheafHom F F).1.map (homOfLE hWU).op s) :=
      congrArg _ htW
    have h2 : (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_right : W ⊓ U₀ ≤ U₀)).op
        ((CategoryTheory.sheafHom F F).1.map (homOfLE (le_sup_left : U₀ ≤ U₀ ⊔ V₀)).op s) =
      (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_right : W ⊓ U₀ ≤ U₀)).op
        (toOver U₀ (𝟙 F)) :=
      congrArg _ hs1
    rw [← toOver_fromTop t, sheafHom_map_toOver, sheafHom_map_toOver] at h1
    rw [sheafHom_map_toOver] at h2
    have h3 :
        (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_left : W ⊓ U₀ ≤ W)).op
          ((CategoryTheory.sheafHom F F).1.map (homOfLE hWU).op s) =
        (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_right : W ⊓ U₀ ≤ U₀)).op
          ((CategoryTheory.sheafHom F F).1.map (homOfLE (le_sup_left : U₀ ≤ U₀ ⊔ V₀)).op s) :=
      sheafHom_ext fun _ _ => rfl
    exact h1.trans (h3.trans h2)
  · rw [agreesOn_iff_toOver_eq]
    have h1 : (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_left : W ⊓ V₀ ≤ W)).op
        ((CategoryTheory.sheafHom F F).1.map (homOfLE (le_top : W ≤ ⊤)).op t) =
      (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_left : W ⊓ V₀ ≤ W)).op
        ((CategoryTheory.sheafHom F F).1.map (homOfLE hWU).op s) :=
      congrArg _ htW
    have h2 : (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_right : W ⊓ V₀ ≤ V₀)).op
        ((CategoryTheory.sheafHom F F).1.map (homOfLE (le_sup_right : V₀ ≤ U₀ ⊔ V₀)).op s) =
      (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_right : W ⊓ V₀ ≤ V₀)).op
        (toOver V₀ 0) :=
      congrArg _ hs2
    rw [← toOver_fromTop t, sheafHom_map_toOver, sheafHom_map_toOver] at h1
    rw [sheafHom_map_toOver] at h2
    have h3 :
        (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_left : W ⊓ V₀ ≤ W)).op
          ((CategoryTheory.sheafHom F F).1.map (homOfLE hWU).op s) =
        (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_right : W ⊓ V₀ ≤ V₀)).op
          ((CategoryTheory.sheafHom F F).1.map (homOfLE (le_sup_right : V₀ ≤ U₀ ⊔ V₀)).op s) :=
      sheafHom_ext fun _ _ => rfl
    exact h1.trans (h3.trans h2)

end DirectionAB

section DirectionCA

private lemma pou_imp_soft
    {X : Type} [TopologicalSpace X]
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X))
    (hpou : HasPartitionsOfUnity F) :
    IsSoft (CategoryTheory.sheafHom F F) := by
  intro K hK U hKU s
  let cov : Bool → Opens (TopCat.of X) := fun b =>
    if b then U else ⟨Kᶜ, hK.isOpen_compl⟩
  have hcov : (⋃ b : Bool, (cov b : Set X)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ K
    · exact ⟨true, hKU hx⟩
    · exact ⟨false, hx⟩
  obtain ⟨f, hsupp, _, hsum⟩ := hpou Bool cov hcov
  have hsum_global : f true + f false = 𝟙 F := by
    choose Wx Sx hxW hzero hS using hsum
    apply eq_of_agreesOn_top
    refine agreesOn_of_cover Wx ⊤ ?_ ?_
    · intro x _
      rw [Opens.mem_iSup]
      exact ⟨x, hxW x⟩
    · intro x
      have hsub : AgreesOn (∑ b : Bool, f b) (∑ b ∈ Sx x, f b) (Wx x) := by
        have hsplit : (∑ b : Bool, f b) = (∑ b ∈ Sx x, f b) + (∑ b ∈ (Sx x)ᶜ, f b) := by
          rw [← Finset.sum_union disjoint_compl_right]
          simp
        rw [hsplit]
        have hrem : AgreesOn (∑ b ∈ (Sx x)ᶜ, f b) 0 (Wx x) := by
          have h0 : (0 : F ⟶ F) = ∑ _b ∈ (Sx x)ᶜ, (0 : F ⟶ F) := by simp
          rw [h0]
          exact agreesOn_sum (Sx x)ᶜ f (fun _ => 0) (Wx x)
            (fun b hb => hzero x b (Finset.mem_compl.mp hb))
        have hadd := agreesOn_add (agreesOn_refl (∑ b ∈ Sx x, f b) (Wx x)) hrem
        simpa using hadd
      have hbool : (∑ b : Bool, f b) = f true + f false := by
        simp
      rw [← hbool]
      exact agreesOn_mono inf_le_right (agreesOn_trans hsub (hS x))
  let V₁ : Opens (TopCat.of X) := ⟨(endSupport (f true))ᶜ, (isClosed_endSupport (f true)).isOpen_compl⟩
  let V₂ : Opens (TopCat.of X) := ⟨(endSupport (f false))ᶜ, (isClosed_endSupport (f false)).isOpen_compl⟩
  have hUV₁ : U ⊔ V₁ = ⊤ := by
    ext x
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
    by_cases hx : x ∈ endSupport (f true)
    · exact Or.inl (hsupp true hx)
    · exact Or.inr hx
  have hKV₂ : K ⊆ (V₂ : Set X) := by
    intro x hx hxS
    exact hsupp false hxS hx
  have hf1_zero_V₁ : AgreesOn (f true) 0 V₁ := agreesOn_zero_compl_endSupport (f true)
  have hf2_zero_V₂ : AgreesOn (f false) 0 V₂ := agreesOn_zero_compl_endSupport (f false)
  let W : Opens (TopCat.of X) := U ⊓ V₂
  have hf1_id_W : AgreesOn (f true) (𝟙 F) W := by
    have hf2W : AgreesOn (f false) 0 W := agreesOn_mono inf_le_right hf2_zero_V₂
    have h1 : AgreesOn (f true) (𝟙 F - f false) W := by
      have : f true = 𝟙 F - f false := eq_sub_of_add_eq hsum_global
      rw [this]
      exact agreesOn_refl _ W
    have h2 : AgreesOn (𝟙 F - f false) (𝟙 F - 0) W :=
      agreesOn_sub (agreesOn_refl (𝟙 F) W) hf2W
    simpa using agreesOn_trans h1 h2
  let s₁ : (CategoryTheory.sheafHom F F).1.obj (op U) := toOver U (f true) ≫ s
  have hcompat :
      (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_left : U ⊓ V₁ ≤ U)).op s₁ =
      (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_right : U ⊓ V₁ ≤ V₁)).op (toOver V₁ 0) := by
    apply sheafHom_ext
    intro V hV
    change (f true).hom.app (op V) ≫ s.hom.app (op (Over.mk (homOfLE (hV.trans inf_le_left)))) =
      (0 : F ⟶ F).hom.app (op V)
    have hV0 : (f true).hom.app (op V) = (0 : F ⟶ F).hom.app (op V) :=
      hf1_zero_V₁ V (hV.trans inf_le_right)
    rw [hV0]
    change (0 : F.1.obj (op V) ⟶ F.1.obj (op V)) ≫ _ = 0
    exact Limits.zero_comp
  obtain ⟨tUV, htU, _⟩ := glue_two_sheafHom U V₁ s₁ (toOver V₁ 0) hcompat
  let t : (CategoryTheory.sheafHom F F).1.obj (op ⊤) :=
    (CategoryTheory.sheafHom F F).1.map (eqToHom hUV₁.symm).op tUV
  refine ⟨t, W, inf_le_left, Set.subset_inter hKU hKV₂, ?_⟩
  apply sheafHom_ext
  intro V hVW
  have h1 :
      ((CategoryTheory.sheafHom F F).1.map (homOfLE (le_top : W ≤ ⊤)).op t).hom.app
        (op (Over.mk (homOfLE hVW))) =
      ((CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_left : W ≤ U)).op s₁).hom.app
        (op (Over.mk (homOfLE hVW))) := by
    have hcomp :
        (CategoryTheory.sheafHom F F).1.map (homOfLE (le_top : W ≤ ⊤)).op t =
        (CategoryTheory.sheafHom F F).1.map (homOfLE (inf_le_left : W ≤ U)).op
          ((CategoryTheory.sheafHom F F).1.map (homOfLE (le_sup_left : U ≤ U ⊔ V₁)).op tUV) := by
      dsimp [t]
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
      congr 2
    rw [hcomp, htU]
  rw [h1]
  change (f true).hom.app (op V) ≫ s.hom.app (op (Over.mk (homOfLE (hVW.trans inf_le_left)))) =
    s.hom.app (op (Over.mk (homOfLE (hVW.trans inf_le_left))))
  rw [hf1_id_W V hVW]
  change 𝟙 (F.1.obj (op V)) ≫ _ = _
  exact Category.id_comp _

end DirectionCA

section DirectionBC

variable {X : Type} [TopologicalSpace X]
variable {F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)}

private noncomputable def prodOneSub {ι : Type} (η : ι → (F ⟶ F)) : List ι → (F ⟶ F)
  | [] => 𝟙 F
  | j :: js => (𝟙 F - η j) ≫ prodOneSub η js

private lemma prodOneSub_append {ι : Type} (η : ι → (F ⟶ F)) (L : List ι) (a : ι) :
    prodOneSub η (L ++ [a]) = prodOneSub η L ≫ (𝟙 F - η a) := by
  induction L with
  | nil => simp [prodOneSub]
  | cons j js ih =>
      simp [prodOneSub, ih, Category.assoc]

private lemma prodOneSub_agreesOn_zero_of_mem {ι : Type} (η : ι → (F ⟶ F))
    {N : Opens (TopCat.of X)} {L : List ι} {a : ι}
    (ha : a ∈ L) (hη : AgreesOn (η a) (𝟙 F) N) :
    AgreesOn (prodOneSub η L) 0 N := by
  induction L with
  | nil => cases ha
  | cons j js ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hmem
      · dsimp [prodOneSub]
        have h1 : AgreesOn (𝟙 F - η a) 0 N := by
          have := agreesOn_sub (agreesOn_refl (𝟙 F) N) hη
          simpa using this
        have h2 := agreesOn_comp h1 (agreesOn_refl (prodOneSub η js) N)
        simpa using h2
      · dsimp [prodOneSub]
        have h2 := agreesOn_comp (agreesOn_refl (𝟙 F - η j) N) (ih hmem)
        simpa using h2

private lemma prodOneSub_agreesOn_of_pairwise {ι : Type} [LinearOrder ι]
    (η : ι → (F ⟶ F)) (N : Opens (TopCat.of X)) :
    ∀ (n : ℕ) (L₁ L₂ : List ι), L₁.length + L₂.length ≤ n →
      L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ j ∈ L₁, j ∉ L₂ → AgreesOn (η j) 0 N) →
      (∀ j ∈ L₂, j ∉ L₁ → AgreesOn (η j) 0 N) →
      AgreesOn (prodOneSub η L₁) (prodOneSub η L₂) N := by
  intro n
  induction n with
  | zero =>
      intro L₁ L₂ hlen _ _ _ _
      cases L₁ <;> cases L₂
      · exact agreesOn_refl _ N
      · simp at hlen
      · simp at hlen
      · simp at hlen
  | succ n ih =>
      intro L₁ L₂ hlen hp1 hp2 h12 h21
      cases L₁ with
      | nil =>
          cases L₂ with
          | nil => exact agreesOn_refl _ N
          | cons k ks =>
              dsimp [prodOneSub]
              have hk0 : AgreesOn (η k) 0 N :=
                h21 k (List.mem_cons_self ..) (by simp)
              have hk1 : AgreesOn (𝟙 F - η k) (𝟙 F) N := by
                have := agreesOn_sub (agreesOn_refl (𝟙 F) N) hk0
                simpa using this
              have hks := ih [] ks (by simp at hlen ⊢; omega) List.Pairwise.nil
                (List.pairwise_cons.mp hp2).2
                (by simp)
                (fun j hj _ => h21 j (List.mem_cons_of_mem k hj) (by simp))
              have hcomp := agreesOn_comp (agreesOn_symm hk1) hks
              simpa [prodOneSub] using hcomp
      | cons j js =>
          cases L₂ with
          | nil =>
              dsimp [prodOneSub]
              have hj0 : AgreesOn (η j) 0 N :=
                h12 j (List.mem_cons_self ..) (by simp)
              have hj1 : AgreesOn (𝟙 F - η j) (𝟙 F) N := by
                have := agreesOn_sub (agreesOn_refl (𝟙 F) N) hj0
                simpa using this
              have hjs := ih js [] (by simp at hlen ⊢; omega)
                (List.pairwise_cons.mp hp1).2 List.Pairwise.nil
                (fun x hx _ => h12 x (List.mem_cons_of_mem j hx) (by simp))
                (by simp)
              have hcomp := agreesOn_comp hj1 hjs
              simpa [prodOneSub] using hcomp
          | cons k ks =>
              obtain ⟨hjlt, hpjs⟩ := List.pairwise_cons.mp hp1
              obtain ⟨hklt, hpks⟩ := List.pairwise_cons.mp hp2
              rcases lt_trichotomy j k with hjk | rfl | hkj
              · have hjnot : j ∉ k :: ks := by
                  intro hm
                  simp only [List.mem_cons] at hm
                  rcases hm with rfl | hmks
                  · exact lt_irrefl _ hjk
                  · exact lt_asymm hjk (hklt j hmks)
                have hj0 : AgreesOn (η j) 0 N := h12 j (List.mem_cons_self ..) hjnot
                have hj1 : AgreesOn (𝟙 F - η j) (𝟙 F) N := by
                  have := agreesOn_sub (agreesOn_refl (𝟙 F) N) hj0
                  simpa using this
                have hjs := ih js (k :: ks) (by simp at hlen ⊢; omega) hpjs hp2
                  (fun x hx hxnot => h12 x (List.mem_cons_of_mem j hx) hxnot)
                  (fun x hx hxnot => h21 x hx (by
                    intro hm
                    simp only [List.mem_cons] at hm
                    rcases hm with rfl | hmjs
                    · exact hjnot hx
                    · exact hxnot hmjs))
                change AgreesOn ((𝟙 F - η j) ≫ prodOneSub η js) (prodOneSub η (k :: ks)) N
                have hcomp := agreesOn_comp hj1 hjs
                simpa [Category.id_comp] using hcomp
              · have hjs := ih js ks (by simp at hlen ⊢; omega) hpjs hpks
                  (fun x hx hxnot => h12 x (List.mem_cons_of_mem j hx) (by
                    intro hm
                    simp only [List.mem_cons] at hm
                    rcases hm with rfl | hmks
                    · exact lt_irrefl _ (hjlt x hx)
                    · exact hxnot hmks))
                  (fun x hx hxnot => h21 x (List.mem_cons_of_mem j hx) (by
                    intro hm
                    simp only [List.mem_cons] at hm
                    rcases hm with rfl | hmjs
                    · exact lt_irrefl _ (hklt x hx)
                    · exact hxnot hmjs))
                dsimp [prodOneSub]
                exact agreesOn_comp (agreesOn_refl (𝟙 F - η j) N) hjs
              · have hknot : k ∉ j :: js := by
                  intro hm
                  simp only [List.mem_cons] at hm
                  rcases hm with rfl | hmjs
                  · exact lt_irrefl _ hkj
                  · exact lt_asymm hkj (hjlt k hmjs)
                have hk0 : AgreesOn (η k) 0 N := h21 k (List.mem_cons_self ..) hknot
                have hk1 : AgreesOn (𝟙 F - η k) (𝟙 F) N := by
                  have := agreesOn_sub (agreesOn_refl (𝟙 F) N) hk0
                  simpa using this
                have hks := ih (j :: js) ks (by simp at hlen ⊢; omega) hp1 hpks
                  (fun x hx hxnot => h12 x hx (by
                    intro hm
                    simp only [List.mem_cons] at hm
                    rcases hm with rfl | hmks
                    · exact hknot hx
                    · exact hxnot hmks))
                  (fun x hx hxnot => h21 x (List.mem_cons_of_mem k hx) hxnot)
                change AgreesOn (prodOneSub η (j :: js)) ((𝟙 F - η k) ≫ prodOneSub η ks) N
                have hcomp := agreesOn_comp (agreesOn_symm hk1) hks
                simpa [Category.id_comp] using hcomp

private lemma list_sum_prefix_prodOneSub {ι : Type} [LinearOrder ι]
    (η : ι → (F ⟶ F)) (L : List ι) (hL : L.Pairwise (· < ·)) :
    (L.map (fun i => prodOneSub η (L.filter (fun j => decide (j < i))) ≫ η i)).sum =
      𝟙 F - prodOneSub η L := by
  induction L using List.reverseRecOn with
  | nil =>
      simp [prodOneSub]
  | append_singleton L a ih =>
      have hpa := List.pairwise_append.mp hL
      have hLpw : L.Pairwise (· < ·) := hpa.1
      have hlt : ∀ x ∈ L, x < a := fun x hx => hpa.2.2 x hx a (List.mem_singleton_self a)
      have hmap :
          ((L ++ [a]).map (fun i => prodOneSub η ((L ++ [a]).filter (fun j => decide (j < i))) ≫ η i)) =
          (L.map (fun i => prodOneSub η (L.filter (fun j => decide (j < i))) ≫ η i)) ++
          [prodOneSub η L ≫ η a] := by
        rw [List.map_append, List.map_singleton]
        congr 1
        · apply List.map_congr_left
          intro i hi
          have hia : i < a := hlt i hi
          have hfilt : (L ++ [a]).filter (fun j => decide (j < i)) =
              L.filter (fun j => decide (j < i)) := by
            rw [List.filter_append, List.filter_singleton]
            have hnot : ¬ (a < i) := not_lt_of_gt hia
            simp [hnot]
          rw [hfilt]
        · congr 1
          have hfilt : (L ++ [a]).filter (fun j => decide (j < a)) = L := by
            rw [List.filter_append, List.filter_singleton]
            simp only [lt_self_iff_false, decide_false, cond_false, List.append_nil]
            exact List.filter_eq_self.mpr (fun x hx => decide_eq_true (hlt x hx))
          rw [hfilt]
      rw [hmap, List.sum_append, List.sum_singleton, ih hLpw, prodOneSub_append]
      rw [Preadditive.comp_sub, Category.comp_id]
      abel

private lemma pairwise_lt_eq_of_mem_iff {ι : Type} [LinearOrder ι] :
    ∀ {L₁ L₂ : List ι}, L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
  intro L₁
  induction L₁ with
  | nil =>
      intro L₂ _ _ hmem
      cases L₂ with
      | nil => rfl
      | cons b bs =>
          have := (hmem b).mpr (List.mem_cons_self ..)
          simp at this
  | cons a as ih =>
      intro L₂ h1 h2 hmem
      cases L₂ with
      | nil =>
          have := (hmem a).mp (List.mem_cons_self ..)
          simp at this
      | cons b bs =>
          obtain ⟨halt, hpas⟩ := List.pairwise_cons.mp h1
          obtain ⟨hblt, hpbs⟩ := List.pairwise_cons.mp h2
          have hab : a = b := by
            have ha2 : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
            have hb1 : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
            simp only [List.mem_cons] at ha2 hb1
            rcases ha2 with rfl | habs
            · rfl
            · rcases hb1 with rfl | hbas
              · rfl
              · exact False.elim (lt_asymm (hblt a habs) (halt b hbas))
          subst hab
          congr 1
          refine ih hpas hpbs fun x => ?_
          have hx := hmem x
          simp only [List.mem_cons] at hx
          constructor
          · intro hxa
            rcases hx.mp (Or.inr hxa) with rfl | hxb
            · exact False.elim (lt_irrefl _ (halt x hxa))
            · exact hxb
          · intro hxb
            rcases hx.mpr (Or.inr hxb) with rfl | hxa
            · exact False.elim (lt_irrefl _ (hblt x hxb))
            · exact hxa

private lemma filter_sort_eq {ι : Type} [LinearOrder ι] (S : Finset ι) (i : ι) :
    (S.sort (· ≤ ·)).filter (fun j => decide (j < i)) =
      (S.filter (· < i)).sort (· ≤ ·) := by
  refine pairwise_lt_eq_of_mem_iff ((Finset.sortedLT_sort S).pairwise.filter _)
    (Finset.sortedLT_sort (S.filter (· < i))).pairwise fun x => ?_
  simp [Finset.mem_sort]

private lemma sum_prefix_prodOneSub {ι : Type} [LinearOrder ι]
    (η : ι → (F ⟶ F)) (S : Finset ι) :
    ∑ i ∈ S, prodOneSub η ((S.filter (· < i)).sort (· ≤ ·)) ≫ η i =
      𝟙 F - prodOneSub η (S.sort (· ≤ ·)) := by
  have hpw : (S.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have hlist := list_sum_prefix_prodOneSub η (S.sort (· ≤ ·)) hpw
  have hcongr :
      ((S.sort (· ≤ ·)).map
        (fun i => prodOneSub η ((S.sort (· ≤ ·)).filter (fun j => decide (j < i))) ≫ η i)) =
      ((S.sort (· ≤ ·)).map
        (fun i => prodOneSub η ((S.filter (· < i)).sort (· ≤ ·)) ≫ η i)) := by
    apply List.map_congr_left
    intro i _
    rw [filter_sort_eq]
  rw [hcongr] at hlist
  have hsum :
      (∑ i ∈ S, prodOneSub η ((S.filter (· < i)).sort (· ≤ ·)) ≫ η i) =
      ((S.sort (· ≤ ·)).map
        (fun i => prodOneSub η ((S.filter (· < i)).sort (· ≤ ·)) ≫ η i)).sum := by
    change (S.val.map _).sum = _
    rw [← Finset.sort_eq S (· ≤ ·), Multiset.map_coe, Multiset.sum_coe]
  rw [hsum, hlist]

private lemma sep_imp_pou_linearOrder
    {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X))
    (hsep : HasSeparationEndomorphisms F)
    (ι : Type) [LinearOrder ι] (U : ι → Opens (TopCat.of X))
    (hUcov : (⋃ i, (U i : Set X)) = Set.univ) :
    ∃ (f : ι → (F ⟶ F)),
      (∀ i, endSupport (f i) ⊆ (U i : Set X)) ∧
      LocallyFinite (fun i => endSupport (f i)) ∧
      ∀ x : X, ∃ (W : Opens (TopCat.of X)) (S : Finset ι),
        x ∈ (W : Set X) ∧
        (∀ i, i ∉ S → AgreesOn (f i) 0 W) ∧
        AgreesOn (∑ i ∈ S, f i) (𝟙 F) W := by
  obtain ⟨V, hVopen, hVcov, hVfin, hVU⟩ :=
    precise_refinement (fun i => (U i : Set X)) (fun i => (U i).2) hUcov
  obtain ⟨V₁, hV₁cov, hV₁open, hV₁sub⟩ :=
    exists_iUnion_eq_closure_subset hVopen hVfin.point_finite hVcov
  have hV₁fin : LocallyFinite V₁ := hVfin.subset fun i => subset_closure.trans (hV₁sub i)
  obtain ⟨W, hWcov, hWopen, hWsub⟩ :=
    exists_iUnion_eq_closure_subset hV₁open hV₁fin.point_finite hV₁cov
  have hex_eta : ∀ i : ι, ∃ (η : F ⟶ F) (P Q : Opens (TopCat.of X)),
      closure (W i) ⊆ (P : Set X) ∧ (V₁ i)ᶜ ⊆ (Q : Set X) ∧
      AgreesOn η (𝟙 F) P ∧ AgreesOn η 0 Q := by
    intro i
    exact hsep (closure (W i)) (V₁ i)ᶜ isClosed_closure (hV₁open i).isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (hWsub i))
  choose η P Q hWP hVQ hηP hηQ using hex_eta
  have hex_nbhd : ∀ x : X, ∃ (N : Opens (TopCat.of X)) (S : Finset ι),
      x ∈ (N : Set X) ∧ ∀ j : ι, j ∉ S → Disjoint (V j) (N : Set X) := by
    intro x
    obtain ⟨t, ht, hfin⟩ := hVfin x
    obtain ⟨Nset, hNt, hNo, hxN⟩ := mem_nhds_iff.mp ht
    refine ⟨⟨Nset, hNo⟩, hfin.toFinset, hxN, fun j hj => ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    apply hj
    rw [Set.Finite.mem_toFinset]
    exact hne.mono (Set.inter_subset_inter_right _ hNt)
  choose N S hxN hSN using hex_nbhd
  have hηN_zero : ∀ x : X, ∀ j : ι, j ∉ S x → AgreesOn (η j) 0 (N x) := by
    intro x j hj
    have hsub : (N x : Set X) ⊆ (Q j : Set X) := by
      intro y hy
      apply hVQ j
      intro hyV₁
      exact Set.disjoint_left.mp (hSN x j hj) (subset_closure.trans (hV₁sub j) hyV₁) hy
    exact agreesOn_mono hsub (hηQ j)
  let localF : ι → X → (F ⟶ F) := fun i x =>
    prodOneSub η (((S x).filter (· < i)).sort (· ≤ ·)) ≫ η i
  have hNcov : (⋃ x : X, (N x : Set X)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨x, hxN x⟩
  have hex_f : ∀ i : ι, ∃ fi : F ⟶ F, ∀ x : X, AgreesOn fi (localF i x) (N x) := by
    intro i
    refine glue_globalEnd N hNcov (localF i) ?_
    intro x y
    let L₁ := ((S x).filter (· < i)).sort (· ≤ ·)
    let L₂ := ((S y).filter (· < i)).sort (· ≤ ·)
    have hprod : AgreesOn (prodOneSub η L₁) (prodOneSub η L₂) (N x ⊓ N y) := by
      refine prodOneSub_agreesOn_of_pairwise η (N x ⊓ N y) (L₁.length + L₂.length) L₁ L₂ le_rfl
        (Finset.sortedLT_sort _).pairwise (Finset.sortedLT_sort _).pairwise ?_ ?_
      · intro j hj1 hj2
        have hjlt : j < i := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hj1)).2
        have hjnoty : j ∉ S y := by
          intro hmy
          exact hj2 ((Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨hmy, hjlt⟩))
        exact agreesOn_mono inf_le_right (hηN_zero y j hjnoty)
      · intro j hj2 hj1
        have hjlt : j < i := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hj2)).2
        have hjnotx : j ∉ S x := by
          intro hmx
          exact hj1 ((Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨hmx, hjlt⟩))
        exact agreesOn_mono inf_le_left (hηN_zero x j hjnotx)
    exact agreesOn_comp hprod (agreesOn_refl (η i) (N x ⊓ N y))
  choose f hf using hex_f
  have hfQ_zero : ∀ i : ι, AgreesOn (f i) 0 (Q i) := by
    intro i
    refine agreesOn_of_cover N (Q i) ?_ ?_
    · intro x _
      rw [Opens.mem_iSup]
      exact ⟨x, hxN x⟩
    · intro x
      have h1 : AgreesOn (f i) (localF i x) (Q i ⊓ N x) :=
        agreesOn_mono inf_le_right (hf i x)
      have h2 : AgreesOn (η i) 0 (Q i ⊓ N x) :=
        agreesOn_mono inf_le_left (hηQ i)
      have h3 : AgreesOn (localF i x) 0 (Q i ⊓ N x) := by
        have := agreesOn_comp (agreesOn_refl (prodOneSub η (((S x).filter (· < i)).sort (· ≤ ·)))
          (Q i ⊓ N x)) h2
        simpa [localF] using this
      exact agreesOn_trans h1 h3
  have hsuppV : ∀ i : ι, endSupport (f i) ⊆ V i := by
    intro i
    have h1 : endSupport (f i) ⊆ (Q i : Set X)ᶜ :=
      endSupport_subset_compl_of_agreesOn_zero (hfQ_zero i)
    have h2 : (Q i : Set X)ᶜ ⊆ V₁ i := by
      intro x hx
      by_contra hxV₁
      exact hx (hVQ i hxV₁)
    exact h1.trans (h2.trans (subset_closure.trans (hV₁sub i)))
  refine ⟨f, fun i => (hsuppV i).trans (hVU i), hVfin.subset hsuppV, ?_⟩
  intro x
  have hxW_exists : x ∈ ⋃ i, W i := hWcov.symm ▸ Set.mem_univ x
  rw [Set.mem_iUnion] at hxW_exists
  obtain ⟨i₀, hxi₀⟩ := hxW_exists
  let M : Opens (TopCat.of X) := N x ⊓ P i₀
  have hxM : x ∈ (M : Set X) := ⟨hxN x, hWP i₀ (subset_closure hxi₀)⟩
  have hi₀S : i₀ ∈ S x := by
    by_contra hnot
    exact Set.disjoint_left.mp (hSN x i₀ hnot)
      (subset_closure.trans (hV₁sub i₀) (subset_closure.trans (hWsub i₀) hxi₀)) (hxN x)
  refine ⟨M, S x, hxM, ?_, ?_⟩
  · intro i hi
    have hsub : (M : Set X) ⊆ (Q i : Set X) := by
      intro y hy
      apply hVQ i
      intro hyV₁
      exact Set.disjoint_left.mp (hSN x i hi) (subset_closure.trans (hV₁sub i) hyV₁) hy.1
    exact agreesOn_mono hsub (hfQ_zero i)
  · have hsum_eq : AgreesOn (∑ i ∈ S x, f i) (∑ i ∈ S x, localF i x) M :=
      agreesOn_sum (S x) f (fun i => localF i x) M (fun i _ => agreesOn_mono inf_le_left (hf i x))
    have htelescope : (∑ i ∈ S x, localF i x) = 𝟙 F - prodOneSub η ((S x).sort (· ≤ ·)) :=
      sum_prefix_prodOneSub η (S x)
    have hprod_zero : AgreesOn (prodOneSub η ((S x).sort (· ≤ ·))) 0 M :=
      prodOneSub_agreesOn_zero_of_mem η ((Finset.mem_sort _).mpr hi₀S)
        (agreesOn_mono inf_le_right (hηP i₀))
    have hsub_id : AgreesOn (𝟙 F - prodOneSub η ((S x).sort (· ≤ ·))) (𝟙 F) M := by
      have := agreesOn_sub (agreesOn_refl (𝟙 F) M) hprod_zero
      simpa using this
    rw [htelescope] at hsum_eq
    exact agreesOn_trans hsum_eq hsub_id

private lemma sep_imp_pou
    {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X))
    (hsep : HasSeparationEndomorphisms F) :
    HasPartitionsOfUnity F := by
  intro ι U hUcov
  classical
  exact @sep_imp_pou_linearOrder X _ _ _ F hsep ι (linearOrderOfSTO WellOrderingRel) U hUcov

end DirectionBC

end OMA.P_mo_238831

theorem OMA.solution : type_of% @OMA.S_mo_238831.main := by
  intro X _ _ _ F
  have hAB := OMA.P_mo_238831.soft_imp_sep F
  have hBC := OMA.P_mo_238831.sep_imp_pou F
  have hCA := OMA.P_mo_238831.pou_imp_soft F
  exact ⟨⟨hAB, fun h => hCA (hBC h)⟩, ⟨hBC, fun h => hAB (hCA h)⟩, ⟨hCA, fun h => hBC (hAB h)⟩⟩
