import OMAStatements.S_mo_269483

section Proof

open OMA.S_mo_269483 Topology
open scoped Classical

private abbrev X : Type := ℕ → Bool

private lemma not_injective_X_nat (G : X → ℕ) : ¬ Function.Injective G := by
  intro hG
  let b : X := fun n => ! (if h : ∃ x : X, G x = n then h.choose n else false)
  have hb : ∃ x : X, G x = G b := ⟨b, rfl⟩
  have hcb : hb.choose = b := hG hb.choose_spec
  have h1 : b (G b) = ! (if h : ∃ x : X, G x = G b then h.choose (G b) else false) := rfl
  rw [dif_pos hb, hcb] at h1
  cases h : b (G b) <;> simp [h] at h1

private abbrev Λ₀ : Type := {S : Set X // S.Countable}

private def supΛ (S T : Λ₀) : Λ₀ := ⟨S.1 ∪ T.1, S.2.union T.2⟩
private lemma supΛ_left (S T : Λ₀) : S ≤ supΛ S T := Set.subset_union_left
private lemma supΛ_right (S T : Λ₀) : T ≤ supΛ S T := Set.subset_union_right

private def E (S : Λ₀) : Type :=
  {f : S.1 → ℕ // Function.Injective f ∧ (Set.range f)ᶜ.Infinite}

private noncomputable def eEmpty : E ⟨∅, Set.countable_empty⟩ :=
  ⟨fun x => False.elim x.2, fun x => False.elim x.2, by
    rw [Set.range_eq_empty, Set.compl_empty]
    exact Set.infinite_univ⟩

private noncomputable def res {S T : Λ₀} (h : S ≤ T) (g : E T) : E S :=
  ⟨fun x => g.1 ⟨x.1, h x.2⟩,
    fun x y hxy => Subtype.ext (congrArg (Subtype.val : T.1 → X) (g.2.1 hxy)),
    g.2.2.mono (Set.compl_subset_compl.mpr (by
      rintro n ⟨x, rfl⟩
      exact ⟨⟨x.1, h x.2⟩, rfl⟩))⟩

private lemma res_refl (S : Λ₀) (g : E S) : res (le_refl S) g = g := rfl

private lemma res_trans {S T U : Λ₀} (h₁ : S ≤ T) (h₂ : T ≤ U) (g : E U) :
    res (h₁.trans h₂) g = res h₁ (res h₂ g) := rfl

private lemma res_surjective {S T : Λ₀} (h : S ≤ T) : Function.Surjective (res h) := by
  intro f
  have : Infinite ((Set.range f.1)ᶜ : Set ℕ) := f.2.2.to_subtype
  let emb : ℕ ↪ ((Set.range f.1)ᶜ : Set ℕ) := Infinite.natEmbedding _
  have hc : Countable (T.1 \ S.1 : Set X) := (T.2.mono Set.sdiff_subset).to_subtype
  obtain ⟨φ, hφ⟩ := @exists_injective_nat (T.1 \ S.1 : Set X) hc
  let g : T.1 → ℕ := fun x =>
    if hx : x.1 ∈ S.1 then f.1 ⟨x.1, hx⟩ else (emb (2 * φ ⟨x.1, x.2, hx⟩)).1
  have hg_inj : Function.Injective g := by
    intro x y hxy
    dsimp [g] at hxy
    by_cases hx : x.1 ∈ S.1 <;> by_cases hy : y.1 ∈ S.1
    · rw [dif_pos hx, dif_pos hy] at hxy
      exact Subtype.ext (congrArg (Subtype.val : S.1 → X) (f.2.1 hxy))
    · rw [dif_pos hx, dif_neg hy] at hxy
      exact False.elim ((emb (2 * φ ⟨y.1, y.2, hy⟩)).2 ⟨⟨x.1, hx⟩, hxy⟩)
    · rw [dif_neg hx, dif_pos hy] at hxy
      exact False.elim ((emb (2 * φ ⟨x.1, x.2, hx⟩)).2 ⟨⟨y.1, hy⟩, hxy.symm⟩)
    · rw [dif_neg hx, dif_neg hy] at hxy
      have he : 2 * φ ⟨x.1, x.2, hx⟩ = 2 * φ ⟨y.1, y.2, hy⟩ :=
        emb.injective (Subtype.ext hxy)
      have hφxy : (⟨x.1, x.2, hx⟩ : (T.1 \ S.1 : Set X)) = ⟨y.1, y.2, hy⟩ :=
        hφ (by omega)
      exact Subtype.ext (congrArg (Subtype.val : (T.1 \ S.1 : Set X) → X) hφxy)
  have hg_inf : (Set.range g)ᶜ.Infinite := by
    let oddMap : ℕ → ℕ := fun k => (emb (2 * k + 1)).1
    have hodd_inj : Function.Injective oddMap := by
      intro a b hab
      have := emb.injective (Subtype.ext hab)
      omega
    refine (Set.infinite_range_of_injective hodd_inj).mono ?_
    rintro _ ⟨k, rfl⟩ ⟨x, hx⟩
    dsimp [g] at hx
    by_cases hxs : x.1 ∈ S.1
    · rw [dif_pos hxs] at hx
      exact (emb (2 * k + 1)).2 ⟨⟨x.1, hxs⟩, hx⟩
    · rw [dif_neg hxs] at hx
      have := emb.injective (Subtype.ext hx)
      omega
  refine ⟨⟨g, hg_inj, hg_inf⟩, Subtype.ext (funext fun x => ?_)⟩
  simp [res, g]

private abbrev F (S : Λ₀) : Type := E S →₀ ℝ

private noncomputable def pMap {S T : Λ₀} (h : S ≤ T) : F T →ₗ[ℝ] F S :=
  Finsupp.lmapDomain ℝ ℝ (res h)

private lemma pMap_surjective {S T : Λ₀} (h : S ≤ T) : Function.Surjective (pMap h) :=
  Finsupp.mapDomain_surjective (res_surjective h)

private lemma pMap_refl (S : Λ₀) (ξ : F S) : pMap (le_refl S) ξ = ξ := by
  change Finsupp.mapDomain (res (le_refl S)) ξ = ξ
  have : res (le_refl S) = id := funext (res_refl S)
  rw [this, Finsupp.mapDomain_id]

private lemma pMap_trans {S T U : Λ₀} (h₁ : S ≤ T) (h₂ : T ≤ U) (ξ : F U) :
    pMap (h₁.trans h₂) ξ = pMap h₁ (pMap h₂ ξ) := by
  simp only [pMap, Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  rfl

private lemma lim_F_eq_zero (ξ : ∀ S : Λ₀, F S)
    (hξ : ∀ {S T : Λ₀} (h : S ≤ T), pMap h (ξ T) = ξ S) :
    ∀ S : Λ₀, ξ S = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨S₀, hS₀⟩ := hne
  have hcard_mono : ∀ {S T : Λ₀} (h : S ≤ T), (ξ S).support.card ≤ (ξ T).support.card := by
    intro S T h
    rw [← hξ h]
    exact (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le
  have hbdd : ∃ Sstar : Λ₀, ∀ T : Λ₀, (ξ T).support.card ≤ (ξ Sstar).support.card := by
    by_contra hnb
    push Not at hnb
    have hrec : ∀ n : ℕ, ∃ S : Λ₀, n ≤ (ξ S).support.card := by
      intro n
      induction n with
      | zero => exact ⟨S₀, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨S, hS⟩ := ih
        obtain ⟨T, hT⟩ := hnb S
        exact ⟨T, by omega⟩
    choose S_seq hS_seq using hrec
    let S_inf : Λ₀ := ⟨⋃ n, (S_seq n).1, Set.countable_iUnion fun n => (S_seq n).2⟩
    have hle : ∀ n : ℕ, n ≤ (ξ S_inf).support.card := fun n =>
      (hS_seq n).trans (hcard_mono (Set.subset_iUnion (fun k => (S_seq k).1) n))
    exact Nat.lt_irrefl _ (hle ((ξ S_inf).support.card + 1))
  obtain ⟨Sstar, hSstar⟩ := hbdd
  have hpos : 0 < (ξ Sstar).support.card :=
    lt_of_lt_of_le (Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hS₀)) (hSstar S₀)
  obtain ⟨fstar, hfstar⟩ := Finset.card_pos.mp hpos
  have hbij : ∀ {S T : Λ₀} (h : Sstar ≤ S) (h' : S ≤ T),
      (ξ S).support = (ξ T).support.image (res h') ∧ Set.InjOn (res h') (ξ T).support := by
    intro S T h h'
    have hsub : (ξ S).support ⊆ (ξ T).support.image (res h') := by
      rw [← hξ h']
      exact Finsupp.mapDomain_support
    have hcard_eq : (ξ S).support.card = (ξ T).support.card :=
      le_antisymm (hcard_mono h') (le_trans (hSstar T) (le_antisymm (hSstar S) (hcard_mono h) ▸ le_rfl))
    have himg_card : ((ξ T).support.image (res h')).card = (ξ T).support.card :=
      le_antisymm Finset.card_image_le (hcard_eq ▸ Finset.card_le_card hsub)
    exact ⟨Finset.eq_of_subset_of_card_le hsub (by rw [himg_card, hcard_eq]),
      Finset.card_image_iff.mp himg_card⟩
  have hex_uniq : ∀ (T : Λ₀) (h : Sstar ≤ T),
      ∃! g ∈ (ξ T).support, res h g = fstar := by
    intro T h
    obtain ⟨heq, hinj⟩ := hbij (le_refl Sstar) h
    have hfmem : fstar ∈ (ξ T).support.image (res h) := heq ▸ hfstar
    rcases Finset.mem_image.mp hfmem with ⟨g, hg, hgf⟩
    exact ⟨g, ⟨hg, hgf⟩, fun g' ⟨hg', hgf'⟩ => hinj hg' hg (hgf'.trans hgf.symm)⟩
  let Tx : X → Λ₀ := fun x => ⟨insert x Sstar.1, Sstar.2.insert x⟩
  have hTx : ∀ x : X, Sstar ≤ Tx x := fun x => Set.subset_insert x Sstar.1
  let gx : ∀ x : X, E (Tx x) := fun x => (hex_uniq (Tx x) (hTx x)).choose
  let G : X → ℕ := fun x => (gx x).1 ⟨x, Set.mem_insert x Sstar.1⟩
  refine not_injective_X_nat G ?_
  intro x y hGxy
  let Txy : Λ₀ := ⟨insert x (insert y Sstar.1), (Sstar.2.insert y).insert x⟩
  have hx_le : Tx x ≤ Txy := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)
  have hy_le : Tx y ≤ Txy := Set.subset_insert x _
  have hs_le : Sstar ≤ Txy := (hTx y).trans hy_le
  let gxy := (hex_uniq Txy hs_le).choose
  have hgxy_spec := (hex_uniq Txy hs_le).choose_spec.1
  have hgx_eq : res hx_le gxy = gx x := by
    apply (hex_uniq (Tx x) (hTx x)).choose_spec.2
    refine ⟨?_, ?_⟩
    · have := (hbij (hTx x) hx_le).1
      rw [this]
      exact Finset.mem_image_of_mem _ hgxy_spec.1
    · rw [← res_trans (hTx x) hx_le gxy]
      exact hgxy_spec.2
  have hgy_eq : res hy_le gxy = gx y := by
    apply (hex_uniq (Tx y) (hTx y)).choose_spec.2
    refine ⟨?_, ?_⟩
    · have := (hbij (hTx y) hy_le).1
      rw [this]
      exact Finset.mem_image_of_mem _ hgxy_spec.1
    · rw [← res_trans (hTx y) hy_le gxy]
      exact hgxy_spec.2
  have hGx : G x = gxy.1 ⟨x, Set.mem_insert _ _⟩ := by
    dsimp [G]
    rw [← hgx_eq]
    rfl
  have hGy : G y = gxy.1 ⟨y, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩ := by
    dsimp [G]
    rw [← hgy_eq]
    rfl
  rw [hGx, hGy] at hGxy
  exact congrArg (Subtype.val : Txy.1 → X) (gxy.2.1 hGxy)

private noncomputable def B (S : Λ₀) : Module.Dual ℝ (F S) →ₗ[ℝ] F S →ₗ[ℝ] ℝ := LinearMap.id

private noncomputable def V₀ (S : Λ₀) : Type := WeakBilin (B S)

private noncomputable instance (S : Λ₀) : AddCommGroup (V₀ S) :=
  WeakBilin.instAddCommGroup (B S)

private noncomputable instance (S : Λ₀) : Module ℝ (V₀ S) :=
  inferInstanceAs (Module ℝ (WeakBilin (B S)))

private noncomputable instance (S : Λ₀) : TopologicalSpace (V₀ S) :=
  WeakBilin.instTopologicalSpace (B S)

private instance (S : Λ₀) : IsTopologicalAddGroup (V₀ S) :=
  WeakBilin.instIsTopologicalAddGroup (B S)

private instance (S : Λ₀) : ContinuousSMul ℝ (V₀ S) :=
  WeakBilin.instContinuousSMul (B S)

private instance (S : Λ₀) : LocallyConvexSpace ℝ (V₀ S) :=
  WeakBilin.locallyConvexSpace

private lemma V₀_ext {S : Λ₀} {v w : V₀ S} (h : ∀ ξ : F S, B S v ξ = B S w ξ) : v = w :=
  LinearMap.ext h

private lemma V₀_t2 (S : Λ₀) : T2Space (V₀ S) :=
  (WeakBilin.isEmbedding (B := B S) Function.injective_id).t2Space

private noncomputable def V_lcs (S : Λ₀) : LCSpace where
  carrier := V₀ S
  addCommGroup := inferInstance
  module := inferInstance
  topSpace := inferInstance
  topAddGroup := inferInstance
  contSMul := inferInstance
  lcs := inferInstance

private noncomputable def ι₀ {S T : Λ₀} (h : S ≤ T) : V₀ S →L[ℝ] V₀ T where
  toLinearMap :=
    { toFun := fun (v : Module.Dual ℝ (F S)) => (v.comp (pMap h) : Module.Dual ℝ (F T))
      map_add' := fun _v _w => V₀_ext fun _ => rfl
      map_smul' := fun _c _v => V₀_ext fun _ => rfl }
  cont := WeakBilin.continuous_of_continuous_eval (B T) fun y =>
    WeakBilin.eval_continuous (B S) (pMap h y)

private lemma ι₀_id (S : Λ₀) (v : V₀ S) : ι₀ (le_refl S) v = v :=
  V₀_ext fun ξ => by
    change B S v (pMap (le_refl S) ξ) = B S v ξ
    rw [pMap_refl]

private lemma ι₀_comp {S T U : Λ₀} (h₁ : S ≤ T) (h₂ : T ≤ U) (v : V₀ S) :
    ι₀ (h₁.trans h₂) v = ι₀ h₂ (ι₀ h₁ v) :=
  V₀_ext fun ξ => by
    change B S v (pMap (h₁.trans h₂) ξ) = B S v (pMap h₁ (pMap h₂ ξ))
    rw [pMap_trans]

private lemma ι₀_emb {S T : Λ₀} (h : S ≤ T) : IsEmbedding (ι₀ h) := by
  let eS : V₀ S → (F S → ℝ) := fun v x => B S v x
  let eT : V₀ T → (F T → ℝ) := fun w y => B T w y
  have heS : IsEmbedding eS := WeakBilin.isEmbedding (B := B S) Function.injective_id
  have heT : IsEmbedding eT := WeakBilin.isEmbedding (B := B T) Function.injective_id
  let pre : (F S → ℝ) → (F T → ℝ) := fun g y => g (pMap h y)
  have hpre_inj : Function.Injective pre := by
    intro g₁ g₂ h12
    ext x
    obtain ⟨y, rfl⟩ := pMap_surjective h x
    exact congrFun h12 y
  have hpre_ind : IsInducing pre := by
    refine ⟨?_⟩
    change (⨅ x : F S, TopologicalSpace.induced (fun g : F S → ℝ => g x) inferInstance) =
      TopologicalSpace.induced pre
        (⨅ y : F T, TopologicalSpace.induced (fun g : F T → ℝ => g y) inferInstance)
    rw [induced_iInf]
    refine le_antisymm (le_iInf fun y => ?_) (le_iInf fun x => ?_)
    · rw [induced_compose]
      exact iInf_le _ (pMap h y)
    · obtain ⟨y, hy⟩ := pMap_surjective h x
      refine (iInf_le _ y).trans_eq ?_
      rw [induced_compose]
      congr 1
      ext g
      simp [pre, hy]
  have hpre_emb : IsEmbedding pre := ⟨hpre_ind, hpre_inj⟩
  have hcomp_emb : IsEmbedding (eT ∘ ι₀ h) := by
    change IsEmbedding (pre ∘ eS)
    exact hpre_emb.comp heS
  exact hcomp_emb.of_comp (ι₀ h).continuous heT.continuous

private noncomputable def D₀ : StrictDirectedLCS where
  Λ := Λ₀
  preorder := inferInstance
  directed := ⟨fun S T => ⟨supΛ S T, supΛ_left S T, supΛ_right S T⟩⟩
  V := V_lcs
  t2 := V₀_t2
  ι := @ι₀
  ι_id := ι₀_id
  ι_comp := @ι₀_comp
  ι_emb := @ι₀_emb

private def colimRel (a b : Σ S : Λ₀, V₀ S) : Prop :=
  ∃ (U : Λ₀) (ha : a.1 ≤ U) (hb : b.1 ≤ U), ι₀ ha a.2 = ι₀ hb b.2

private lemma colimRel_equiv : Equivalence colimRel where
  refl a := ⟨a.1, le_rfl, le_rfl, rfl⟩
  symm := fun ⟨U, ha, hb, h⟩ => ⟨U, hb, ha, h.symm⟩
  trans := by
    rintro ⟨S, u⟩ ⟨T, v⟩ ⟨R, w⟩ ⟨U₁, hS, hT₁, h₁⟩ ⟨U₂, hT₂, hR, h₂⟩
    let U := supΛ U₁ U₂
    refine ⟨U, hS.trans (supΛ_left U₁ U₂), hR.trans (supΛ_right U₁ U₂), ?_⟩
    have h1 : ι₀ (hS.trans (supΛ_left U₁ U₂)) u = ι₀ (hT₁.trans (supΛ_left U₁ U₂)) v := by
      rw [ι₀_comp hS (supΛ_left U₁ U₂) u, ι₀_comp hT₁ (supΛ_left U₁ U₂) v, h₁]
    have h2 : ι₀ (hT₂.trans (supΛ_right U₁ U₂)) v = ι₀ (hR.trans (supΛ_right U₁ U₂)) w := by
      rw [ι₀_comp hT₂ (supΛ_right U₁ U₂) v, ι₀_comp hR (supΛ_right U₁ U₂) w, h₂]
    exact h1.trans h2

private def colimSetoid : Setoid (Σ S : Λ₀, V₀ S) :=
  ⟨colimRel, colimRel_equiv⟩

private def W₀ : Type := Quotient colimSetoid

private def jFun (S : Λ₀) (v : V₀ S) : W₀ :=
  Quotient.mk colimSetoid ⟨S, v⟩

private lemma jFun_compat {S T : Λ₀} (h : S ≤ T) (v : V₀ S) :
    jFun T (ι₀ h v) = jFun S v :=
  Quotient.sound ⟨T, le_rfl, h, ι₀_id T (ι₀ h v)⟩

private lemma jFun_eq_iff {S T : Λ₀} (v : V₀ S) (w : V₀ T) :
    jFun S v = jFun T w ↔ ∃ (U : Λ₀) (hS : S ≤ U) (hT : T ≤ U), ι₀ hS v = ι₀ hT w :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

private noncomputable def wZero : W₀ := jFun ⟨∅, Set.countable_empty⟩ 0

private noncomputable def wAdd : W₀ → W₀ → W₀ :=
  Quotient.lift₂
    (fun a b => jFun (supΛ a.1 b.1) (ι₀ (supΛ_left a.1 b.1) a.2 + ι₀ (supΛ_right a.1 b.1) b.2))
    (by
      rintro ⟨S₁, v₁⟩ ⟨T₁, w₁⟩ ⟨S₂, v₂⟩ ⟨T₂, w₂⟩ ⟨U₁, hS₁, hS₂, hv⟩ ⟨U₂, hT₁, hT₂, hw⟩
      let M₁ := supΛ S₁ T₁
      let M₂ := supΛ S₂ T₂
      let U := supΛ (supΛ M₁ M₂) (supΛ U₁ U₂)
      have hM₁ : M₁ ≤ U := (supΛ_left M₁ M₂).trans (supΛ_left _ _)
      have hM₂ : M₂ ≤ U := (supΛ_right M₁ M₂).trans (supΛ_left _ _)
      have hU₁ : U₁ ≤ U := (supΛ_left U₁ U₂).trans (supΛ_right _ _)
      have hU₂ : U₂ ≤ U := (supΛ_right U₁ U₂).trans (supΛ_right _ _)
      refine Quotient.sound ⟨U, hM₁, hM₂, ?_⟩
      simp only [map_add, ← ι₀_comp]
      have hv' : ι₀ ((supΛ_left S₁ T₁).trans hM₁) v₁ = ι₀ ((supΛ_left S₂ T₂).trans hM₂) v₂ := by
        have h1 : ι₀ (hS₁.trans hU₁) v₁ = ι₀ (hS₂.trans hU₁) v₂ := by
          rw [ι₀_comp hS₁ hU₁ v₁, ι₀_comp hS₂ hU₁ v₂, hv]
        exact h1
      have hw' : ι₀ ((supΛ_right S₁ T₁).trans hM₁) w₁ = ι₀ ((supΛ_right S₂ T₂).trans hM₂) w₂ := by
        have h2 : ι₀ (hT₁.trans hU₂) w₁ = ι₀ (hT₂.trans hU₂) w₂ := by
          rw [ι₀_comp hT₁ hU₂ w₁, ι₀_comp hT₂ hU₂ w₂, hw]
        exact h2
      rw [hv', hw'])

private noncomputable def wNeg : W₀ → W₀ :=
  Quotient.lift (fun a => jFun a.1 (-a.2))
    (by
      rintro ⟨S, v⟩ ⟨T, w⟩ ⟨U, hS, hT, h⟩
      refine Quotient.sound ⟨U, hS, hT, ?_⟩
      simp [map_neg, h])

private noncomputable def wSmul (c : ℝ) : W₀ → W₀ :=
  Quotient.lift (fun a => jFun a.1 (c • a.2))
    (by
      rintro ⟨S, v⟩ ⟨T, w⟩ ⟨U, hS, hT, h⟩
      refine Quotient.sound ⟨U, hS, hT, ?_⟩
      simp [map_smul, h])

private lemma jFun_zero (S : Λ₀) : jFun S 0 = wZero :=
  Quotient.sound ⟨supΛ S ⟨∅, Set.countable_empty⟩, supΛ_left _ _, supΛ_right _ _, by simp⟩

private lemma jFun_add (S : Λ₀) (v w : V₀ S) : wAdd (jFun S v) (jFun S w) = jFun S (v + w) := by
  change jFun (supΛ S S) (ι₀ (supΛ_left S S) v + ι₀ (supΛ_right S S) w) = jFun S (v + w)
  rw [← map_add, jFun_compat]

private noncomputable instance : Zero W₀ := ⟨wZero⟩
private noncomputable instance : Add W₀ := ⟨wAdd⟩
private noncomputable instance : Neg W₀ := ⟨wNeg⟩
private noncomputable instance : SMul ℝ W₀ := ⟨wSmul⟩

private noncomputable instance : AddCommGroup W₀ where
  add := wAdd
  zero := wZero
  neg := wNeg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by
    refine Quotient.ind fun a => Quotient.ind fun b => Quotient.ind fun c => ?_
    let U := supΛ (supΛ a.1 b.1) c.1
    have ha : a.1 ≤ U := (supΛ_left a.1 b.1).trans (supΛ_left _ _)
    have hb : b.1 ≤ U := (supΛ_right a.1 b.1).trans (supΛ_left _ _)
    have hc : c.1 ≤ U := supΛ_right _ _
    change wAdd (wAdd (jFun a.1 a.2) (jFun b.1 b.2)) (jFun c.1 c.2) =
      wAdd (jFun a.1 a.2) (wAdd (jFun b.1 b.2) (jFun c.1 c.2))
    rw [← jFun_compat ha a.2, ← jFun_compat hb b.2, ← jFun_compat hc c.2]
    simp only [jFun_add, add_assoc]
  zero_add := Quotient.ind fun ⟨S, v⟩ => by
    change wAdd wZero (jFun S v) = jFun S v
    rw [← jFun_zero S, jFun_add, zero_add]
  add_zero := Quotient.ind fun ⟨S, v⟩ => by
    change wAdd (jFun S v) wZero = jFun S v
    rw [← jFun_zero S, jFun_add, add_zero]
  neg_add_cancel := Quotient.ind fun ⟨S, v⟩ => by
    change wAdd (jFun S (-v)) (jFun S v) = wZero
    rw [jFun_add, neg_add_cancel, jFun_zero]
  add_comm := Quotient.ind fun a => Quotient.ind fun b => by
    let U := supΛ a.1 b.1
    have ha : a.1 ≤ U := supΛ_left _ _
    have hb : b.1 ≤ U := supΛ_right _ _
    change wAdd (jFun a.1 a.2) (jFun b.1 b.2) = wAdd (jFun b.1 b.2) (jFun a.1 a.2)
    rw [← jFun_compat ha a.2, ← jFun_compat hb b.2]
    simp only [jFun_add, add_comm]

private noncomputable instance : Module ℝ W₀ where
  smul := wSmul
  one_smul := Quotient.ind fun ⟨S, v⟩ => congrArg (jFun S) (one_smul ℝ v)
  mul_smul c₁ c₂ := Quotient.ind fun ⟨S, v⟩ => congrArg (jFun S) (mul_smul c₁ c₂ v)
  smul_zero c := by
    change wSmul c wZero = wZero
    rw [← jFun_zero ⟨∅, Set.countable_empty⟩]
    exact congrArg (jFun _) (smul_zero c)
  smul_add c := Quotient.ind fun a => Quotient.ind fun b => by
    let U := supΛ a.1 b.1
    have ha : a.1 ≤ U := supΛ_left _ _
    have hb : b.1 ≤ U := supΛ_right _ _
    change wSmul c (wAdd (jFun a.1 a.2) (jFun b.1 b.2)) =
      wAdd (wSmul c (jFun a.1 a.2)) (wSmul c (jFun b.1 b.2))
    rw [← jFun_compat ha a.2, ← jFun_compat hb b.2]
    rw [jFun_add]
    change jFun U (c • (ι₀ ha a.2 + ι₀ hb b.2)) =
      wAdd (jFun U (c • ι₀ ha a.2)) (jFun U (c • ι₀ hb b.2))
    rw [jFun_add]
    exact congrArg (jFun U) (smul_add c _ _)
  add_smul c₁ c₂ := Quotient.ind fun ⟨S, v⟩ => by
    change jFun S ((c₁ + c₂) • v) = wAdd (jFun S (c₁ • v)) (jFun S (c₂ • v))
    rw [jFun_add, add_smul]
  zero_smul := Quotient.ind fun ⟨S, v⟩ => by
    change jFun S ((0 : ℝ) • v) = wZero
    rw [zero_smul, jFun_zero]

private noncomputable def jLin (S : Λ₀) : V₀ S →ₗ[ℝ] W₀ where
  toFun := jFun S
  map_add' v w := (jFun_add S v w).symm
  map_smul' _ _ := rfl

private lemma W₀_nontrivial : Nontrivial W₀ := by
  let S₀ : Λ₀ := ⟨∅, Set.countable_empty⟩
  let v₀ : V₀ S₀ :=
    ({ toFun := fun ξ => ξ.sum (fun _ c => c)
       map_add' := fun ξ η => Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
       map_smul' := fun c ξ => by
         change (c • ξ).sum (fun _ r => r) = c * ξ.sum (fun _ r => r)
         rw [Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.mul_sum]
         simp [smul_eq_mul] } : Module.Dual ℝ (F S₀))
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have h1 : B S₀ v₀ (Finsupp.single eEmpty 1) = 0 := by
      rw [h]; rfl
    change (Finsupp.single eEmpty (1 : ℝ)).sum (fun _ c => c) = 0 at h1
    simp at h1
  refine ⟨⟨jLin S₀ v₀, 0, fun h => hv₀ ?_⟩⟩
  change jFun S₀ v₀ = jFun S₀ 0 at h
  obtain ⟨U, h1, _, heq⟩ := (jFun_eq_iff v₀ 0).mp h
  rw [map_zero] at heq
  exact (ι₀_emb h1).injective (heq.trans (map_zero (ι₀ h1)).symm)

private noncomputable def colimLift {M : Type} [AddCommGroup M] [Module ℝ M]
    (k : ∀ S : Λ₀, V₀ S →ₗ[ℝ] M)
    (hk : ∀ {S T : Λ₀} (h : S ≤ T) (v : V₀ S), k T (ι₀ h v) = k S v) :
    W₀ →ₗ[ℝ] M where
  toFun := Quotient.lift (fun a => k a.1 a.2) (by
    rintro ⟨S, v⟩ ⟨T, w⟩ hrel
    rcases hrel with ⟨U, hS, hT, h⟩
    rw [← hk hS v, ← hk hT w, h])
  map_add' := Quotient.ind fun a => Quotient.ind fun b => by
    let U := supΛ a.1 b.1
    have ha : a.1 ≤ U := supΛ_left _ _
    have hb : b.1 ≤ U := supΛ_right _ _
    change Quotient.lift (fun x => k x.1 x.2) _ (wAdd (jFun a.1 a.2) (jFun b.1 b.2)) =
      k a.1 a.2 + k b.1 b.2
    rw [← jFun_compat ha a.2, ← jFun_compat hb b.2, jFun_add]
    change k U (ι₀ ha a.2 + ι₀ hb b.2) = k a.1 a.2 + k b.1 b.2
    rw [map_add, hk ha, hk hb]
  map_smul' c := Quotient.ind fun ⟨S, v⟩ => by
    change k S (c • v) = c • k S v
    exact map_smul (k S) c v

private def Q_fam : Type := {q : Seminorm ℝ W₀ // ∀ S : Λ₀, Continuous (q ∘ jLin S)}

private noncomputable def pW : SeminormFamily ℝ W₀ Q_fam := fun q => q.1

private noncomputable instance : TopologicalSpace W₀ := pW.moduleFilterBasis.topology

private lemma W_withSeminorms : WithSeminorms pW := ⟨rfl⟩

private instance : IsTopologicalAddGroup W₀ := W_withSeminorms.topologicalAddGroup
private instance : ContinuousSMul ℝ W₀ := W_withSeminorms.continuousSMul
private instance : LocallyConvexSpace ℝ W₀ := W_withSeminorms.toLocallyConvexSpace

private noncomputable def W_lcs : LCSpace where
  carrier := W₀
  addCommGroup := inferInstance
  module := inferInstance
  topSpace := inferInstance
  topAddGroup := inferInstance
  contSMul := inferInstance
  lcs := inferInstance

private noncomputable def jCLM (S : Λ₀) : (D₀.V S).carrier →L[ℝ] W_lcs.carrier where
  toLinearMap := jLin S
  cont := WithSeminorms.continuous_of_continuous_comp W_withSeminorms (jLin S) fun q => q.2 S

private lemma W_isColimit : IsLocallyConvexColimit D₀ W_lcs jCLM := by
  refine ⟨fun {a b} hab v => jFun_compat hab v, ?_⟩
  intro Z k hk
  let u₀ : W₀ →ₗ[ℝ] Z.carrier := colimLift (fun S => (k S).toLinearMap) hk
  have hz : WithSeminorms (gaugeSeminormFamily ℝ Z.carrier) := with_gaugeSeminormFamily
  have hu_cont : Continuous u₀ := by
    refine WithSeminorms.continuous_of_continuous_comp hz u₀ fun s => ?_
    let r : Seminorm ℝ Z.carrier := gaugeSeminormFamily ℝ Z.carrier s
    have hr_cont : Continuous r := hz.continuous_seminorm s
    let q : Q_fam := ⟨r.comp u₀, fun S => by
      have heq : (r.comp u₀) ∘ jLin S = r ∘ k S := by
        ext v
        change r (u₀ (jLin S v)) = r (k S v)
        rfl
      rw [heq]
      exact hr_cont.comp (k S).continuous⟩
    exact W_withSeminorms.continuous_seminorm q
  let u : W_lcs.carrier →L[ℝ] Z.carrier := ⟨u₀, hu_cont⟩
  refine ⟨u, fun S v => rfl, fun u' hu' => ?_⟩
  ext w
  refine Quotient.inductionOn w fun ⟨S, v⟩ => ?_
  exact hu' S v

private lemma dual_W_eq_zero (φ : W_lcs.carrier →L[ℝ] ℝ) : φ = 0 := by
  have hrep : ∀ S : Λ₀, ∃ ξ : F S, ∀ v : V₀ S, φ (jCLM S v) = B S v ξ := by
    intro S
    obtain ⟨ξ, hξ⟩ := LinearMap.dualEmbedding_surjective (B S) (φ.comp (jCLM S))
    refine ⟨ξ, fun v => ?_⟩
    have := DFunLike.congr_fun hξ v
    exact this.symm
  choose ξ hξ using hrep
  have hcompat : ∀ {S T : Λ₀} (h : S ≤ T), pMap h (ξ T) = ξ S := by
    intro S T h
    ext e
    let ev : V₀ S :=
      ({ toFun := fun η => η e
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Module.Dual ℝ (F S))
    have h1 := hξ S ev
    have h2 := hξ T (ι₀ h ev)
    have h3 : jCLM T (ι₀ h ev) = jCLM S ev := jFun_compat h ev
    rw [h3] at h2
    rw [h1] at h2
    exact h2.symm
  have hzero := lim_F_eq_zero ξ hcompat
  ext w
  refine Quotient.inductionOn w fun ⟨S, v⟩ => ?_
  change φ (jCLM S v) = 0
  rw [hξ S v, hzero S, map_zero]

private lemma smul_eq_zero_W {c : ℝ} {w : W₀} (h : c • w = 0) : c = 0 ∨ w = 0 := by
  by_cases hc : c = 0
  · exact Or.inl hc
  · right
    calc w = c⁻¹ • (c • w) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = 0 := by rw [h, smul_zero]

private lemma W_not_t2 : ¬ T2Space W_lcs.carrier := by
  intro ht2
  have ht1 : T1Space W₀ := ht2.t1Space
  obtain ⟨w₁, w₂, hw12⟩ := W₀_nontrivial.exists_pair_ne
  have hw : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hw12
  obtain ⟨q, hq⟩ := (W_withSeminorms.separating_iff_T1).mpr ht1 (w₁ - w₂) hw
  have hq_pos : 0 < q.1 (w₁ - w₂) := lt_of_le_of_ne (apply_nonneg q.1 (w₁ - w₂)) (Ne.symm hq)
  let S : Subspace ℝ W₀ := Submodule.span ℝ {w₁ - w₂}
  let f : Module.Dual ℝ S :=
    { toFun := fun x => (Submodule.mem_span_singleton.mp x.2).choose * q.1 (w₁ - w₂)
      map_add' := fun x y => by
        have hx := (Submodule.mem_span_singleton.mp x.2).choose_spec
        have hy := (Submodule.mem_span_singleton.mp y.2).choose_spec
        have hxy := (Submodule.mem_span_singleton.mp (x + y).2).choose_spec
        have hsub : ((Submodule.mem_span_singleton.mp (x + y).2).choose -
            ((Submodule.mem_span_singleton.mp x.2).choose +
              (Submodule.mem_span_singleton.mp y.2).choose)) • (w₁ - w₂) = 0 := by
          rw [sub_smul, add_smul, hxy, hx, hy]
          exact sub_self _
        rcases smul_eq_zero_W hsub with hc | h0
        · rw [sub_eq_zero.mp hc, add_mul]
        · exact False.elim (hw h0)
      map_smul' := fun c x => by
        have hx := (Submodule.mem_span_singleton.mp x.2).choose_spec
        have hcx := (Submodule.mem_span_singleton.mp (c • x).2).choose_spec
        have hsub : ((Submodule.mem_span_singleton.mp (c • x).2).choose -
            c * (Submodule.mem_span_singleton.mp x.2).choose) • (w₁ - w₂) = 0 := by
          rw [sub_smul, mul_smul, hcx, hx]
          exact sub_self _
        rcases smul_eq_zero_W hsub with hc | h0
        · rw [sub_eq_zero.mp hc]; simp [mul_assoc]
        · exact False.elim (hw h0) }
  have hf_le : ∀ x : S, f x ≤ q.1 x.1 := by
    intro x
    have hx := (Submodule.mem_span_singleton.mp x.2).choose_spec
    change (Submodule.mem_span_singleton.mp x.2).choose * q.1 (w₁ - w₂) ≤ q.1 x.1
    conv_rhs => rw [← hx]
    rw [map_smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hq_pos.le
  obtain ⟨g, hg, hgle⟩ := Module.Dual.exists_extension_of_le_seminorm_real S f hf_le
  have hg_cont : Continuous g := by
    refine WithSeminorms.continuous_real_rng W_withSeminorms g ⟨{q}, 1, fun x => ?_⟩
    simpa [pW] using (le_abs_self _).trans (hgle x)
  let φ : W_lcs.carrier →L[ℝ] ℝ := ⟨g, hg_cont⟩
  have hφ0 : φ (w₁ - w₂) = 0 := by
    rw [dual_W_eq_zero φ]
    rfl
  have hmem : w₁ - w₂ ∈ S := Submodule.subset_span (Set.mem_singleton _)
  have hgw := hg ⟨w₁ - w₂, hmem⟩
  have hfw : f ⟨w₁ - w₂, hmem⟩ = q.1 (w₁ - w₂) := by
    change (Submodule.mem_span_singleton.mp hmem).choose * q.1 (w₁ - w₂) = q.1 (w₁ - w₂)
    have hsp := (Submodule.mem_span_singleton.mp hmem).choose_spec
    have hsub : ((Submodule.mem_span_singleton.mp hmem).choose - 1) • (w₁ - w₂) = 0 := by
      rw [sub_smul, one_smul, hsp, sub_self]
    rcases smul_eq_zero_W hsub with hc | h0
    · rw [sub_eq_zero.mp hc, one_mul]
    · exact False.elim (hw h0)
  change g (w₁ - w₂) = 0 at hφ0
  rw [hgw, hfw] at hφ0
  exact hq hφ0

end Proof

theorem OMA.solution : type_of% @OMA.S_mo_269483.main :=
  ⟨D₀, W_lcs, jCLM, W_isColimit, W₀_nontrivial, W_not_t2⟩
