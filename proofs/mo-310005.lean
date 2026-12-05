import OMAStatements.S_mo_310005

/-!
# Proof of mo-310005 (Isbell's non-spatial locale product `ℕ^ℝ`)

We take `I := ℝ` and `X _ := Locale.of (Opens ℕ)` (discrete `ℕ`, which is both spatial and
locally compact).
1. **Product construction**: Let `Rect` be the meet-semilattice of finite-support functions
   `ℝ → Opens ℕ` (taking `⊤` almost everywhere), and let `jNuc : Nucleus (LowerSet Rect)` be
   the coverage closure saturating under empty coordinates and arbitrary joins in a single
   coordinate. Then `P := Locale.of (Set.range jNuc)` with projections `ιProj α` is a
   categorical product in `Locale.{0}`.
2. **Non-spatiality**: Let `PartInj` be the poset of finite partial injections `ℝ ⇀ ℕ` ordered by
   extension, and `BFrame := Set.range dnNuc` be the regular-open frame of `LowerSet PartInj`
   under double-negation `Sᶜᶜ`. Sending `{n}` in coordinate `α` to `{p | p.fn α = some n}`
   induces `Φ : FrameHom PFrame BFrame` mapping `U := ⨆ α ≠ β, ⨆ n, π α {n} ⊓ π β {n}` to `⊥`,
   whereas `Φ ⊤ = ⊤ ≠ ⊥` shows `U ≠ ⊤`. On the other hand, any point `pt : FrameHom PFrame Prop`
   selects a function `f : ℝ → ℕ` with `pt (π α {f α})`, which cannot be injective by
   `Cardinal.not_countable_real`, forcing `pt U ↔ True ↔ pt ⊤`.
-/

namespace MO310005

open CategoryTheory Order TopologicalSpace OMA.S_mo_310005

noncomputable section

private structure Rect : Type where
  toFun : ℝ → Opens ℕ
  finite_ne_top : {i | toFun i ≠ ⊤}.Finite

private lemma Rect.ext {f g : Rect} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f; cases g; congr 1; exact funext h

private instance : PartialOrder Rect where
  le f g := ∀ i, f.toFun i ≤ g.toFun i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 i := (h1 i).trans (h2 i)
  le_antisymm _ _ h1 h2 := Rect.ext fun i => (h1 i).antisymm (h2 i)

private instance : Top Rect where
  top := ⟨fun _ => ⊤, by simp⟩

private instance : OrderTop Rect where
  le_top _ _ := le_top

private instance : SemilatticeInf Rect where
  inf f g :=
    { toFun := fun i => f.toFun i ⊓ g.toFun i
      finite_ne_top := by
        refine (f.finite_ne_top.union g.finite_ne_top).subset ?_
        intro i hi
        change f.toFun i ⊓ g.toFun i ≠ ⊤ at hi
        rw [ne_eq, inf_eq_top_iff, not_and] at hi
        by_cases hf : f.toFun i = ⊤
        · exact Or.inr (hi hf)
        · exact Or.inl hf }
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 i := le_inf (h1 i) (h2 i)

@[simp]
private lemma Rect.top_toFun (β : ℝ) : (⊤ : Rect).toFun β = ⊤ := rfl

@[simp]
private lemma Rect.inf_toFun (f g : Rect) (β : ℝ) :
    (f ⊓ g).toFun β = f.toFun β ⊓ g.toFun β := rfl

private def updateRect (f : Rect) (α : ℝ) (u : Opens ℕ) : Rect where
  toFun := Function.update f.toFun α u
  finite_ne_top := by
    refine (f.finite_ne_top.insert α).subset ?_
    intro i hi
    change Function.update f.toFun α u i ≠ ⊤ at hi
    rw [Function.update_apply] at hi
    split_ifs at hi with h
    · subst h; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ hi

@[simp]
private lemma updateRect_toFun (f : Rect) (α β : ℝ) (u : Opens ℕ) :
    (updateRect f α u).toFun β = Function.update f.toFun α u β := rfl

private def singleRect (α : ℝ) (u : Opens ℕ) : Rect :=
  updateRect ⊤ α u

private lemma singleRect_apply_self (α : ℝ) (u : Opens ℕ) : (singleRect α u).toFun α = u := by
  simp [singleRect]

private lemma singleRect_apply_ne {α β : ℝ} (h : β ≠ α) (u : Opens ℕ) :
    (singleRect α u).toFun β = ⊤ := by
  simp [singleRect, h]

private def IsSat (I : Set Rect) : Prop :=
  IsLowerSet I ∧
  (∀ f : Rect, (∃ α, f.toFun α = ⊥) → f ∈ I) ∧
  (∀ (f : Rect) (α : ℝ) (U : Set (Opens ℕ)),
    (∀ u ∈ U, updateRect f α u ∈ I) → updateRect f α (sSup U) ∈ I)

private def satClosure (S : Set Rect) : Set Rect :=
  ⋂₀ {I : Set Rect | S ⊆ I ∧ IsSat I}

private lemma subset_satClosure (S : Set Rect) : S ⊆ satClosure S :=
  fun _ hx => Set.mem_sInter.mpr fun _ ⟨hS, _⟩ => hS hx

private lemma isSat_satClosure (S : Set Rect) : IsSat (satClosure S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g hfg hf
    rw [satClosure, Set.mem_sInter] at hf ⊢
    intro I hI
    exact hI.2.1 hfg (hf I hI)
  · intro f hf
    rw [satClosure, Set.mem_sInter]
    intro I hI
    exact hI.2.2.1 f hf
  · intro f α U hU
    rw [satClosure, Set.mem_sInter]
    intro I hI
    exact hI.2.2.2 f α U fun u hu => Set.mem_sInter.mp (hU u hu) I hI

private lemma satClosure_min {S I : Set Rect} (hSI : S ⊆ I) (hI : IsSat I) :
    satClosure S ⊆ I :=
  Set.sInter_subset_of_mem ⟨hSI, hI⟩

private lemma updateRect_inf_left (f g : Rect) (α : ℝ) (u : Opens ℕ) :
    updateRect (f ⊓ g) α (u ⊓ g.toFun α) = updateRect f α u ⊓ g := by
  apply Rect.ext; intro β
  by_cases hβ : β = α
  · subst hβ; simp
  · simp [hβ]

private lemma updateRect_inf_right (f g : Rect) (α : ℝ) (u : Opens ℕ) :
    updateRect (f ⊓ g) α (f.toFun α ⊓ u) = f ⊓ updateRect g α u := by
  apply Rect.ext; intro β
  by_cases hβ : β = α
  · subst hβ; simp
  · simp [hβ]

private lemma satClosure_inter (S T : LowerSet Rect) :
    satClosure (S : Set Rect) ∩ satClosure (T : Set Rect) ⊆
      satClosure ((S ⊓ T : LowerSet Rect) : Set Rect) := by
  let J := satClosure ((S ⊓ T : LowerSet Rect) : Set Rect)
  have hJ : IsSat J := isSat_satClosure _
  let K₁ : Set Rect := {f | ∀ g ∈ (T : Set Rect), f ⊓ g ∈ J}
  have hK₁ : IsSat K₁ := by
    refine ⟨?_, ?_, ?_⟩
    · intro f₁ f₂ hf hf₂ g hg
      exact hJ.1 (inf_le_inf_right g hf) (hf₂ g hg)
    · rintro f ⟨α, hα⟩ g _
      exact hJ.2.1 (f ⊓ g) ⟨α, by simp [hα]⟩
    · intro f α U hU g hg
      have hU' : ∀ v ∈ {u ⊓ g.toFun α | u ∈ U}, updateRect (f ⊓ g) α v ∈ J := by
        rintro _ ⟨u, hu, rfl⟩
        rw [updateRect_inf_left]
        exact hU u hu g hg
      have hsup := hJ.2.2 (f ⊓ g) α {u ⊓ g.toFun α | u ∈ U} hU'
      have hdist : sSup {u ⊓ g.toFun α | u ∈ U} = sSup U ⊓ g.toFun α := by
        rw [sSup_inf_eq, iSup_subtype']
        apply le_antisymm
        · simp only [sSup_le_iff, Set.mem_ofPred_eq, forall_exists_index, and_imp]
          rintro _ u hu rfl
          exact le_iSup_of_le ⟨u, hu⟩ le_rfl
        · simp only [iSup_le_iff, Subtype.forall]
          intro u hu
          exact le_sSup ⟨u, hu, rfl⟩
      rwa [hdist, updateRect_inf_left] at hsup
  have hSK₁ : satClosure (S : Set Rect) ⊆ K₁ := by
    refine satClosure_min (fun f hf g hg => ?_) hK₁
    exact subset_satClosure _ ⟨S.lower inf_le_left hf, T.lower inf_le_right hg⟩
  intro x ⟨hxS, hxT⟩
  let K₂ : Set Rect := {g | x ⊓ g ∈ J}
  have hK₂ : IsSat K₂ := by
    refine ⟨?_, ?_, ?_⟩
    · intro g₁ g₂ hg hg₂
      exact hJ.1 (inf_le_inf_left x hg) hg₂
    · rintro g ⟨α, hα⟩
      exact hJ.2.1 (x ⊓ g) ⟨α, by simp [hα]⟩
    · intro g α U hU
      have hU' : ∀ v ∈ {x.toFun α ⊓ u | u ∈ U}, updateRect (x ⊓ g) α v ∈ J := by
        rintro _ ⟨u, hu, rfl⟩
        rw [updateRect_inf_right]
        exact hU u hu
      have hsup := hJ.2.2 (x ⊓ g) α {x.toFun α ⊓ u | u ∈ U} hU'
      have hdist : sSup {x.toFun α ⊓ u | u ∈ U} = x.toFun α ⊓ sSup U := by
        rw [inf_sSup_eq, iSup_subtype']
        apply le_antisymm
        · simp only [sSup_le_iff, Set.mem_ofPred_eq, forall_exists_index, and_imp]
          rintro _ u hu rfl
          exact le_iSup_of_le ⟨u, hu⟩ le_rfl
        · simp only [iSup_le_iff, Subtype.forall]
          intro u hu
          exact le_sSup ⟨u, hu, rfl⟩
      rwa [hdist, updateRect_inf_right] at hsup
  have hTK₂ : satClosure (T : Set Rect) ⊆ K₂ :=
    satClosure_min (fun g hg => hSK₁ hxS g hg) hK₂
  have hxx : x ⊓ x ∈ J := hTK₂ hxT
  simpa [J] using hxx

private def jNuc : Nucleus (LowerSet Rect) where
  toFun S := ⟨satClosure S, (isSat_satClosure S).1⟩
  map_inf' S T := by
    apply le_antisymm
    · exact le_inf
        (satClosure_min (Set.inter_subset_left.trans (subset_satClosure _)) (isSat_satClosure _))
        (satClosure_min (Set.inter_subset_right.trans (subset_satClosure _)) (isSat_satClosure _))
    · exact satClosure_inter S T
  idempotent' S := satClosure_min subset_rfl (isSat_satClosure _)
  le_apply' S := subset_satClosure _

private abbrev PFrame : Type := Set.range jNuc

private def ιProj (α : ℝ) : FrameHom (Opens ℕ) PFrame where
  toFun u := jNuc.restrict (LowerSet.Iic (singleRect α u))
  map_inf' u v := by
    have h : singleRect α (u ⊓ v) = singleRect α u ⊓ singleRect α v := by
      apply Rect.ext; intro β
      by_cases hβ : β = α
      · subst hβ; simp [singleRect]
      · simp [singleRect_apply_ne hβ]
    rw [h, LowerSet.Iic_inf, map_inf]
  map_top' := by
    have h : singleRect α ⊤ = ⊤ := by
      apply Rect.ext; intro β
      by_cases hβ : β = α
      · subst hβ; simp [singleRect]
      · simp [singleRect_apply_ne hβ]
    rw [h, LowerSet.Iic_top, map_top]
  map_sSup' U := by
    rw [sSup_image]
    apply le_antisymm
    · refine jNuc.giRestrict.gc.l_le ?_
      intro f hf
      change f ≤ singleRect α (sSup U) at hf
      have hsat : IsSat ((⨆ u ∈ U, jNuc.restrict (LowerSet.Iic (singleRect α u)) : PFrame).1 : Set Rect) := by
        obtain ⟨S, hS⟩ := (⨆ u ∈ U, jNuc.restrict (LowerSet.Iic (singleRect α u))).2
        rw [← hS]
        exact isSat_satClosure _
      refine hsat.1 hf ?_
      change updateRect ⊤ α (sSup U) ∈ _
      refine hsat.2.2 ⊤ α U fun u hu => ?_
      have hle : jNuc.restrict (LowerSet.Iic (singleRect α u)) ≤
          ⨆ v ∈ U, jNuc.restrict (LowerSet.Iic (singleRect α v)) :=
        le_biSup (fun v => jNuc.restrict (LowerSet.Iic (singleRect α v))) hu
      exact hle (subset_satClosure _ (show singleRect α u ≤ singleRect α u from le_rfl))
    · refine iSup₂_le fun u hu => ?_
      exact OrderHomClass.mono jNuc.restrict (LowerSet.Iic_le.mpr (fun β => by
        by_cases hβ : β = α
        · subst hβ; simpa [singleRect_apply_self] using le_sSup hu
        · simp [singleRect_apply_ne hβ]))

private def lift₀ {B : Type} [Frame B] (φ : ℝ → FrameHom (Opens ℕ) B) (f : Rect) : B :=
  ⨅ α : ℝ, φ α (f.toFun α)

private lemma lift₀_mono {B : Type} [Frame B] (φ : ℝ → FrameHom (Opens ℕ) B) :
    Monotone (lift₀ φ) := fun _ _ hfg =>
  iInf_mono fun α => OrderHomClass.mono (φ α) (hfg α)

private lemma lift₀_inf {B : Type} [Frame B] (φ : ℝ → FrameHom (Opens ℕ) B) (f g : Rect) :
    lift₀ φ (f ⊓ g) = lift₀ φ f ⊓ lift₀ φ g := by
  simp only [lift₀, ← iInf_inf_eq]
  exact iInf_congr fun α => map_inf (φ α) (f.toFun α) (g.toFun α)

private lemma lift₀_bot {B : Type} [Frame B] (φ : ℝ → FrameHom (Opens ℕ) B)
    (f : Rect) (hf : ∃ α, f.toFun α = ⊥) : lift₀ φ f = ⊥ := by
  rcases hf with ⟨α, hα⟩
  exact eq_bot_iff.mpr ((iInf_le _ α).trans (by rw [hα, map_bot]))

private lemma lift₀_sup {B : Type} [Frame B] (φ : ℝ → FrameHom (Opens ℕ) B)
    (f : Rect) (α : ℝ) (U : Set (Opens ℕ)) :
    lift₀ φ (updateRect f α (sSup U)) = ⨆ u ∈ U, lift₀ φ (updateRect f α u) := by
  have hsplit : ∀ u : Opens ℕ,
      lift₀ φ (updateRect f α u) = (⨅ β : {β : ℝ // β ≠ α}, φ β.1 (f.toFun β.1)) ⊓ φ α u := by
    intro u
    apply le_antisymm
    · refine le_inf (le_iInf fun β => (iInf_le _ β.1).trans_eq (by simp [β.2]))
        ((iInf_le _ α).trans_eq (by simp))
    · refine le_iInf fun β => ?_
      by_cases hβ : β = α
      · subst hβ; exact inf_le_right.trans_eq (by simp)
      · exact inf_le_left.trans ((iInf_le _ ⟨β, hβ⟩).trans_eq (by simp [hβ]))
  rw [hsplit (sSup U), map_sSup, inf_sSup_eq, iSup_image]
  simp only [← hsplit]

private def liftLower {B : Type} [Frame B] (φ : ℝ → FrameHom (Opens ℕ) B)
    (S : LowerSet Rect) : B :=
  ⨆ f ∈ (S : Set Rect), lift₀ φ f

private lemma liftLower_sat {B : Type} [Frame B] (φ : ℝ → FrameHom (Opens ℕ) B)
    (S : LowerSet Rect) : liftLower φ (jNuc S) = liftLower φ S := by
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    have hsub : satClosure (S : Set Rect) ⊆ {g | lift₀ φ g ≤ liftLower φ S} := by
      refine satClosure_min (fun g hg => le_biSup (lift₀ φ) hg) ⟨?_, ?_, ?_⟩
      · intro g₁ g₂ hle hg₂; exact (lift₀_mono φ hle).trans hg₂
      · intro g hg; change lift₀ φ g ≤ _; rw [lift₀_bot φ g hg]; exact bot_le
      · intro g α U hU; change lift₀ φ (updateRect g α (sSup U)) ≤ _
        rw [lift₀_sup]; exact iSup₂_le hU
    exact hsub hf
  · exact iSup₂_mono' fun f hf => ⟨f, subset_satClosure _ hf, le_rfl⟩

private lemma liftLower_inf {B : Type} [Frame B] (φ : ℝ → FrameHom (Opens ℕ) B)
    (S T : LowerSet Rect) : liftLower φ (S ⊓ T) = liftLower φ S ⊓ liftLower φ T := by
  apply le_antisymm
  · exact le_inf
      (iSup₂_mono' fun f hf => ⟨f, hf.1, le_rfl⟩)
      (iSup₂_mono' fun f hf => ⟨f, hf.2, le_rfl⟩)
  · simp only [liftLower]
    rw [iSup_inf_eq]; refine iSup_le fun f => ?_
    rw [iSup_inf_eq]; refine iSup_le fun hf => ?_
    rw [inf_iSup_eq]; refine iSup_le fun g => ?_
    rw [inf_iSup_eq]; refine iSup_le fun hg => ?_
    rw [← lift₀_inf]
    exact le_biSup (lift₀ φ) ⟨S.lower inf_le_left hf, T.lower inf_le_right hg⟩

private def liftFrameHom {B : Type} [Frame B] (φ : ℝ → FrameHom (Opens ℕ) B) :
    FrameHom PFrame B where
  toFun y := liftLower φ y.1
  map_inf' x y := liftLower_inf φ x.1 y.1
  map_top' := by
    apply top_unique
    have htop : (⊤ : PFrame).1 = ⊤ := rfl
    change ⊤ ≤ liftLower φ (⊤ : PFrame).1
    rw [htop]
    refine le_iSup_of_le (⊤ : Rect) (le_iSup_of_le (Set.mem_univ _) ?_)
    exact le_iInf fun α => by simp
  map_sSup' T := by
    have hs : (sSup T).1 = jNuc (sSup (Subtype.val '' T)) := rfl
    rw [hs, liftLower_sat, sSup_image, sSup_image]
    apply le_antisymm
    · refine iSup₂_le fun f hf => ?_
      have hf' : f ∈ (⨆ y ∈ T, y.1 : LowerSet Rect) := hf
      rw [LowerSet.mem_iSup_iff] at hf'
      rcases hf' with ⟨y, hfy⟩
      rw [LowerSet.mem_iSup_iff] at hfy
      rcases hfy with ⟨hy, hfy'⟩
      exact (le_biSup (lift₀ φ) hfy').trans (le_biSup (fun y : PFrame => liftLower φ y.1) hy)
    · refine iSup₂_le fun y hy => iSup₂_le fun f hf => ?_
      exact le_iSup_of_le f (le_iSup_of_le
        (LowerSet.mem_iSup_iff.mpr ⟨y, LowerSet.mem_iSup_iff.mpr ⟨hy, hf⟩⟩) le_rfl)

private lemma liftFrameHom_comp {B : Type} [Frame B]
    (φ : ℝ → FrameHom (Opens ℕ) B) (α : ℝ) :
    (liftFrameHom φ).comp (ιProj α) = φ α := by
  ext u
  change liftLower φ (jNuc (LowerSet.Iic (singleRect α u))) = φ α u
  rw [liftLower_sat]
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    exact (iInf_le _ α).trans (OrderHomClass.mono (φ α) (hf α |>.trans_eq (singleRect_apply_self α u)))
  · refine le_iSup_of_le (singleRect α u)
      (le_iSup_of_le (LowerSet.mem_Iic_iff.mpr le_rfl) ?_)
    refine le_iInf fun β => ?_
    by_cases hβ : β = α
    · subst hβ; simp [singleRect_apply_self]
    · simp [singleRect_apply_ne hβ]

private lemma Rect.finset_inf_toFun (s : Finset ℝ) (g : ℝ → Rect) (β : ℝ) :
    (s.inf g).toFun β = s.inf (fun α => (g α).toFun β) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s _ ih => simp [Finset.inf_insert, ih]

private lemma LowerSet.Iic_finset_inf (s : Finset ℝ) (g : ℝ → Rect) :
    LowerSet.Iic (s.inf g) = s.inf (fun α => LowerSet.Iic (g α)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [LowerSet.Iic_top]
  | @insert a s _ ih => simp [Finset.inf_insert, LowerSet.Iic_inf, ih]

private lemma FrameHom.map_finset_inf {A B : Type*} [Frame A] [Frame B] (f : FrameHom A B)
    (s : Finset ℝ) (g : ℝ → A) : f (s.inf g) = s.inf (fun α => f (g α)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s _ ih => simp [Finset.inf_insert, map_inf, ih]

private lemma liftFrameHom_uniq {B : Type} [Frame B]
    (φ : ℝ → FrameHom (Opens ℕ) B) (Ψ : FrameHom PFrame B)
    (hΨ : ∀ α : ℝ, Ψ.comp (ιProj α) = φ α) :
    Ψ = liftFrameHom φ := by
  ext y
  have h1 : ∀ f : Rect,
      Ψ (jNuc.restrict (LowerSet.Iic f)) = lift₀ φ f := by
    intro f
    classical
    let s : Finset ℝ := f.finite_ne_top.toFinset
    have hf_eq : f = s.inf (fun α => singleRect α (f.toFun α)) := by
      apply Rect.ext; intro β
      rw [Rect.finset_inf_toFun]
      by_cases hβ : β ∈ s
      · apply le_antisymm
        · refine Finset.le_inf fun α _ => ?_
          by_cases hα : β = α
          · subst hα; simp [singleRect_apply_self]
          · simp [singleRect_apply_ne hα]
        · exact (Finset.inf_le hβ).trans_eq (singleRect_apply_self β _)
      · have htop : f.toFun β = ⊤ := by
          by_contra hne
          exact hβ (f.finite_ne_top.mem_toFinset.mpr hne)
        rw [htop]
        refine (top_unique (Finset.le_inf fun α hα => ?_)).symm
        have hne : β ≠ α := fun h => hβ (h ▸ hα)
        simp [singleRect_apply_ne hne]
    conv_lhs => rw [hf_eq, LowerSet.Iic_finset_inf]
    rw [FrameHom.map_finset_inf jNuc.restrict, FrameHom.map_finset_inf Ψ]
    have hcomp : ∀ α, Ψ (jNuc.restrict (LowerSet.Iic (singleRect α (f.toFun α)))) =
        φ α (f.toFun α) := fun α => by
      simpa [ιProj] using DFunLike.congr_fun (hΨ α) (f.toFun α)
    simp_rw [hcomp]
    apply le_antisymm
    · refine le_iInf fun α => ?_
      by_cases hα : α ∈ s
      · exact Finset.inf_le hα
      · have htop : f.toFun α = ⊤ := by
          by_contra hne
          exact hα (f.finite_ne_top.mem_toFinset.mpr hne)
        rw [htop, map_top]
        exact le_top
    · refine Finset.le_inf fun α _ => iInf_le _ α
  have hy : y = ⨆ f ∈ (y.1 : Set Rect), jNuc.restrict (LowerSet.Iic f) := by
    apply le_antisymm
    · refine Subtype.coe_le_coe.mp ?_
      intro f hf
      have hle : jNuc.restrict (LowerSet.Iic f) ≤
          ⨆ g ∈ (y.1 : Set Rect), jNuc.restrict (LowerSet.Iic g) :=
        le_biSup (fun g => jNuc.restrict (LowerSet.Iic g)) hf
      exact hle (subset_satClosure _ (show f ≤ f from le_rfl))
    · refine iSup₂_le fun f hf => ?_
      refine jNuc.giRestrict.gc.l_le ?_
      intro g hg
      exact y.1.lower hg hf
  conv_lhs => rw [hy]
  rw [map_iSup]
  simp_rw [map_iSup, h1]
  rfl

-- Finite partial injections ℝ ⇀ ℕ
private structure PartInj : Type where
  fn : ℝ → Option ℕ
  finite_dom : {x | (fn x).isSome}.Finite
  inj : ∀ ⦃x y : ℝ⦄ ⦃n : ℕ⦄, fn x = some n → fn y = some n → x = y

private lemma PartInj.ext {p q : PartInj} (h : ∀ x, p.fn x = q.fn x) : p = q := by
  cases p; cases q; congr 1; exact funext h

private instance : PartialOrder PartInj where
  le p q := ∀ x n, q.fn x = some n → p.fn x = some n
  le_refl _ _ _ h := h
  le_trans _ _ _ hpq hqr x n h := hpq x n (hqr x n h)
  le_antisymm p q hpq hqp := PartInj.ext fun x => by
    cases hpx : p.fn x with
    | none =>
      cases hqx : q.fn x with
      | none => rfl
      | some n =>
        have h := hpx.symm.trans (hpq x n hqx)
        simp at h
    | some n => exact (hqp x n hpx).symm

private def emptyPartInj : PartInj where
  fn _ := none
  finite_dom := by simp
  inj _ _ _ h := by simp at h

private def extendPartInj (p : PartInj) (α : ℝ) (hα : p.fn α = none) (m : ℕ)
    (hm : ∀ x, p.fn x ≠ some m) : PartInj where
  fn := Function.update p.fn α (some m)
  finite_dom := by
    refine (p.finite_dom.insert α).subset ?_
    intro x hx
    change (Function.update p.fn α (some m) x).isSome at hx
    rw [Function.update_apply] at hx
    split_ifs at hx with h
    · subst h; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ hx
  inj := by
    intro x y n hxn hyn
    rw [Function.update_apply] at hxn hyn
    split_ifs at hxn with hx <;> split_ifs at hyn with hy
    · exact hx.trans hy.symm
    · cases hxn; exact absurd hyn (hm y)
    · cases hyn; exact absurd hxn (hm x)
    · exact p.inj hxn hyn

private lemma extendPartInj_le (p : PartInj) (α : ℝ) (hα : p.fn α = none) (m : ℕ)
    (hm : ∀ x, p.fn x ≠ some m) : extendPartInj p α hα m hm ≤ p := by
  intro x n hxn
  change Function.update p.fn α (some m) x = some n
  rw [Function.update_apply]
  split_ifs with hx
  · subst hx; rw [hα] at hxn; simp at hxn
  · exact hxn

private lemma exists_fresh_nat (p : PartInj) (n₀ : ℕ) :
    ∃ m : ℕ, m ≠ n₀ ∧ ∀ x, p.fn x ≠ some m := by
  let used : Finset ℕ := insert n₀ (p.finite_dom.toFinset.image (fun x => (p.fn x).getD 0))
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset used
  refine ⟨m, ?_, fun x hxm => ?_⟩
  · intro h; subst h; exact hm (Finset.mem_insert_self _ _)
  · apply hm
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, ?_, ?_⟩)
    · exact p.finite_dom.mem_toFinset.mpr (by simp [hxm])
    · simp [hxm]

private def dnNuc : Nucleus (LowerSet PartInj) where
  toFun S := Sᶜᶜ
  map_inf' S T := by
    apply le_antisymm
    · exact le_inf (compl_le_compl (compl_le_compl inf_le_left))
        (compl_le_compl (compl_le_compl inf_le_right))
    · have hcc : ∀ x : LowerSet PartInj, x ≤ xᶜᶜ := fun x => by
        change x ≤ (x ⇨ ⊥) ⇨ ⊥
        rw [le_himp_iff, inf_comm]
        exact himp_inf_le
      have hccc : ∀ x : LowerSet PartInj, xᶜᶜᶜ ≤ xᶜ := fun x => compl_le_compl (hcc x)
      change Sᶜᶜ ⊓ Tᶜᶜ ≤ ((S ⊓ T) ⇨ ⊥) ⇨ ⊥
      rw [le_himp_iff, inf_assoc]
      have hy0 : T ≤ (S ⊓ (S ⊓ T)ᶜ) ⇨ ⊥ := by
        rw [le_himp_iff]
        calc T ⊓ (S ⊓ (S ⊓ T)ᶜ) = S ⊓ T ⊓ (S ⊓ T)ᶜ := by ac_rfl
          _ ≤ ⊥ := inf_compl_eq_bot.le
      have hy : Tᶜᶜ ≤ (S ⊓ (S ⊓ T)ᶜ) ⇨ ⊥ := by
        change Tᶜᶜ ≤ (S ⊓ (S ⊓ T)ᶜ)ᶜ
        exact (compl_le_compl (compl_le_compl hy0)).trans (hccc _)
      have hx : S ≤ (Tᶜᶜ ⊓ (S ⊓ T)ᶜ) ⇨ ⊥ := by
        rw [le_himp_iff]
        have hy' := le_himp_iff.mp hy
        calc S ⊓ (Tᶜᶜ ⊓ (S ⊓ T)ᶜ) = Tᶜᶜ ⊓ (S ⊓ (S ⊓ T)ᶜ) := by ac_rfl
          _ ≤ ⊥ := hy'
      have h1 : Sᶜᶜ ≤ (Tᶜᶜ ⊓ (S ⊓ T)ᶜ) ⇨ ⊥ := by
        change Sᶜᶜ ≤ (Tᶜᶜ ⊓ (S ⊓ T)ᶜ)ᶜ
        exact (compl_le_compl (compl_le_compl hx)).trans (hccc _)
      exact le_himp_iff.mp h1
  idempotent' S := by
    have hcc : ∀ x : LowerSet PartInj, x ≤ xᶜᶜ := fun x => by
      change x ≤ (x ⇨ ⊥) ⇨ ⊥
      rw [le_himp_iff, inf_comm]
      exact himp_inf_le
    exact compl_le_compl (hcc Sᶜ)
  le_apply' S := by
    change S ≤ (S ⇨ ⊥) ⇨ ⊥
    rw [le_himp_iff, inf_comm]
    exact himp_inf_le

private lemma mem_compl_lower {α : Type*} [PartialOrder α] {S : LowerSet α} {p : α} :
    p ∈ (Sᶜ : LowerSet α) ↔ ∀ q ≤ p, q ∉ S := by
  rw [← LowerSet.Iic_le]
  change LowerSet.Iic p ≤ S ⇨ ⊥ ↔ _
  rw [le_himp_iff, le_bot_iff]
  constructor
  · intro h q hqp hqS
    have hmem : q ∈ (LowerSet.Iic p ⊓ S : LowerSet α) := ⟨hqp, hqS⟩
    rw [h] at hmem
    exact hmem
  · intro h
    ext q
    simp only [LowerSet.coe_inf, Set.mem_inter_iff, LowerSet.coe_bot,
      Set.mem_empty_iff_false, iff_false, not_and]
    exact h q

private lemma mem_dn_lower {S : LowerSet PartInj} {p : PartInj} :
    p ∈ dnNuc S ↔ ∀ q ≤ p, ∃ r ≤ q, r ∈ S := by
  change p ∈ (Sᶜᶜ : LowerSet PartInj) ↔ _
  rw [mem_compl_lower]
  simp only [mem_compl_lower, not_forall, Classical.not_not]
  exact ⟨fun h q hq => by obtain ⟨r, hrq, hr⟩ := h q hq; exact ⟨r, hrq, hr⟩,
    fun h q hq => by obtain ⟨r, hrq, hr⟩ := h q hq; exact ⟨r, hrq, hr⟩⟩

private abbrev BFrame : Type := Set.range dnNuc

private def uSet (α : ℝ) (n : ℕ) : LowerSet PartInj where
  carrier := {p | p.fn α = some n}
  lower' _ _ hqp hp := hqp α n hp

private lemma uSet_dn (α : ℝ) (n : ℕ) : dnNuc (uSet α n) = uSet α n := by
  apply le_antisymm
  · intro p hp
    change p ∈ dnNuc (uSet α n) at hp
    rw [mem_dn_lower] at hp
    change p.fn α = some n
    cases hpa : p.fn α with
    | none =>
      obtain ⟨m, hm_ne, hm_fresh⟩ := exists_fresh_nat p n
      let q := extendPartInj p α hpa m hm_fresh
      obtain ⟨r, hrq, hr⟩ := hp q (extendPartInj_le p α hpa m hm_fresh)
      have h1 : q.fn α = some m := Function.update_self _ _ _
      have h2 : r.fn α = some m := hrq α m h1
      have h3 : r.fn α = some n := hr
      exact absurd (Option.some.inj (h2.symm.trans h3)) hm_ne
    | some m =>
      by_cases hmn : m = n
      · subst hmn; rfl
      · obtain ⟨r, hrp, hr⟩ := hp p le_rfl
        have h1 : r.fn α = some m := hrp α m hpa
        have h2 : r.fn α = some n := hr
        exact absurd (Option.some.inj (h1.symm.trans h2)) hmn
  · exact dnNuc.le_apply

private def bElem (α : ℝ) (n : ℕ) : BFrame :=
  dnNuc.restrict (uSet α n)

private lemma bElem_eq_top (α : ℝ) : (⨆ n : ℕ, bElem α n) = ⊤ := by
  apply top_unique
  refine Subtype.coe_le_coe.mp ?_
  intro p _
  have hs : ((⨆ n : ℕ, bElem α n : BFrame) : LowerSet PartInj) =
      dnNuc (sSup (Subtype.val '' Set.range (bElem α))) := rfl
  change p ∈ ((⨆ n : ℕ, bElem α n : BFrame) : LowerSet PartInj)
  rw [hs, mem_dn_lower]
  intro q _
  cases hqa : q.fn α with
  | none =>
    obtain ⟨m, _, hm_fresh⟩ := exists_fresh_nat q 0
    refine ⟨extendPartInj q α hqa m hm_fresh, extendPartInj_le q α hqa m hm_fresh, ?_⟩
    rw [sSup_image, LowerSet.mem_iSup_iff]
    refine ⟨bElem α m, LowerSet.mem_iSup_iff.mpr ⟨⟨m, rfl⟩, dnNuc.le_apply ?_⟩⟩
    exact Function.update_self _ _ _
  | some m =>
    refine ⟨q, le_rfl, ?_⟩
    rw [sSup_image, LowerSet.mem_iSup_iff]
    refine ⟨bElem α m, LowerSet.mem_iSup_iff.mpr ⟨⟨m, rfl⟩, dnNuc.le_apply hqa⟩⟩

private lemma bElem_disj_nat (α : ℝ) {n m : ℕ} (hnm : n ≠ m) :
    bElem α n ⊓ bElem α m = ⊥ := by
  apply bot_unique
  refine Subtype.coe_le_coe.mp ?_
  intro p hp
  have hp1 : p ∈ (bElem α n).1 := hp.1
  have hp2 : p ∈ (bElem α m).1 := hp.2
  have h1 : p ∈ (uSet α n : Set PartInj) := by
    have : (bElem α n).1 = uSet α n := uSet_dn α n
    rwa [← this]
  have h2 : p ∈ (uSet α m : Set PartInj) := by
    have : (bElem α m).1 = uSet α m := uSet_dn α m
    rwa [← this]
  exact absurd (Option.some.inj (h1.symm.trans h2)) hnm

private lemma bElem_disj_real {α β : ℝ} (hαβ : α ≠ β) (n : ℕ) :
    bElem α n ⊓ bElem β n = ⊥ := by
  apply bot_unique
  refine Subtype.coe_le_coe.mp ?_
  intro p hp
  have hp1 : p ∈ (bElem α n).1 := hp.1
  have hp2 : p ∈ (bElem β n).1 := hp.2
  have h1 : p.fn α = some n := by
    have heq : (bElem α n).1 = uSet α n := uSet_dn α n
    rw [heq] at hp1
    exact hp1
  have h2 : p.fn β = some n := by
    have heq : (bElem β n).1 = uSet β n := uSet_dn β n
    rw [heq] at hp2
    exact hp2
  exact False.elim (hαβ (p.inj h1 h2))

private lemma bFrame_nontrivial : (⊥ : BFrame) ≠ ⊤ := by
  intro h
  have h1 : ((⊥ : BFrame) : LowerSet PartInj) = ((⊤ : BFrame) : LowerSet PartInj) :=
    congrArg Subtype.val h
  have hmem : emptyPartInj ∈ ((⊤ : BFrame) : LowerSet PartInj) := trivial
  rw [← h1] at hmem
  have hbot : ((⊥ : BFrame) : LowerSet PartInj) = dnNuc ⊥ := rfl
  change emptyPartInj ∈ ((⊥ : BFrame) : LowerSet PartInj) at hmem
  rw [hbot, mem_dn_lower] at hmem
  obtain ⟨r, _, hr⟩ := hmem emptyPartInj le_rfl
  exact hr

private def bMap (α : ℝ) : FrameHom (Opens ℕ) BFrame where
  toFun u := ⨆ n ∈ (u : Set ℕ), bElem α n
  map_inf' u v := by
    apply le_antisymm
    · refine iSup₂_le fun n ⟨hnu, hnv⟩ => le_inf (le_biSup (bElem α) hnu) (le_biSup (bElem α) hnv)
    · rw [iSup_inf_eq]; refine iSup_le fun n => ?_
      rw [iSup_inf_eq]; refine iSup_le fun hn => ?_
      rw [inf_iSup_eq]; refine iSup_le fun m => ?_
      rw [inf_iSup_eq]; refine iSup_le fun hm => ?_
      by_cases hnm : n = m
      · subst hnm; rw [inf_idem]; exact le_biSup (bElem α) ⟨hn, hm⟩
      · rw [bElem_disj_nat α hnm]; exact bot_le
  map_top' := by
    apply top_unique
    rw [← bElem_eq_top α]
    exact iSup_le fun n => le_biSup (bElem α) (Set.mem_univ n)
  map_sSup' U := by
    rw [sSup_image]
    apply le_antisymm
    · refine iSup₂_le fun n hn => ?_
      change n ∈ ⋃ u ∈ U, (u : Set ℕ) at hn
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hn
      rcases hn with ⟨u, hu, hnu⟩
      exact (le_biSup (bElem α) hnu).trans (le_biSup (fun u : Opens ℕ => ⨆ n ∈ (u : Set ℕ), bElem α n) hu)
    · refine iSup₂_le fun u hu => iSup₂_le fun n hnu => ?_
      refine le_iSup_of_le n (le_iSup_of_le ?_ le_rfl)
      change n ∈ ⋃ v ∈ U, (v : Set ℕ)
      exact Set.mem_iUnion₂.mpr ⟨u, hu, hnu⟩

end

end MO310005

open CategoryTheory Order TopologicalSpace OMA.S_mo_310005 MO310005 in
theorem OMA.solution : type_of% @OMA.S_mo_310005.main := by
  refine ⟨ℝ, fun _ => Locale.of (Opens ℕ), fun _ => ⟨?_, ?_⟩, ?_⟩
  · intro u v huv
    apply Opens.ext
    ext n
    let pt : FrameHom (Opens ℕ) Prop :=
      { toFun := fun w => n ∈ w
        map_inf' := fun _ _ => rfl
        map_top' := rfl
        map_sSup' := fun S => by
          apply propext
          simp only [Opens.mem_sSup, sSup_image, iSup_Prop_eq]
          exact ⟨fun ⟨s, hs, hns⟩ => ⟨s, hs, hns⟩, fun ⟨s, hs, hns⟩ => ⟨s, hs, hns⟩⟩ }
    exact huv pt
  · intro u
    apply le_antisymm
    · intro n hn
      change n ∈ ⋃ v ∈ {v : Opens ℕ | WayBelow v u}, (v : Set ℕ)
      refine Set.mem_iUnion₂.mpr ⟨⟨{n}, isOpen_discrete _⟩, ?_, Set.mem_singleton n⟩
      intro S huS
      have hnS : n ∈ ⋃ s ∈ S, (s : Set ℕ) := huS hn
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hnS
      rcases hnS with ⟨s, hsS, hns⟩
      refine ⟨{s}, by simpa, ?_⟩
      intro m hm
      simp only [Finset.sup_singleton, id_eq]
      obtain rfl := Set.mem_singleton_iff.mp hm
      exact hns
    · refine sSup_le fun v hv => ?_
      obtain ⟨T, hT, hvT⟩ := hv {u} (le_sSup rfl)
      refine hvT.trans (Finset.sup_le fun w hw => ?_)
      exact Set.mem_singleton_iff.mp (hT hw) ▸ le_rfl
  · let P : Locale.{0} := Locale.of PFrame
    let π : ∀ α : ℝ, P ⟶ Locale.of (Opens ℕ) := fun α => (Frm.ofHom (ιProj α)).op
    refine ⟨P, π, ⟨?_⟩, ?_⟩
    · refine Limits.Fan.IsLimit.mk (Limits.Fan.mk P π)
        (fun s =>
          let φ : ℝ → FrameHom (Opens ℕ) s.pt := fun α => (s.π.app ⟨α⟩).unop.hom
          (Frm.ofHom (liftFrameHom φ)).op)
        (fun s α => ?_) (fun s m hm => ?_)
      · apply Quiver.Hom.unop_inj
        apply Frm.hom_ext
        let φ : ℝ → FrameHom (Opens ℕ) s.pt := fun β => (s.π.app ⟨β⟩).unop.hom
        exact liftFrameHom_comp φ α
      · apply Quiver.Hom.unop_inj
        apply Frm.hom_ext
        let φ : ℝ → FrameHom (Opens ℕ) s.pt := fun β => (s.π.app ⟨β⟩).unop.hom
        refine liftFrameHom_uniq φ m.unop.hom fun α => ?_
        exact congrArg (fun f => f.unop.hom) (hm α)
    · intro hsp
      let sing : ℕ → Opens ℕ := fun n => ⟨{n}, isOpen_discrete _⟩
      let U : PFrame :=
        ⨆ (α : ℝ) (β : ℝ) (_ : α ≠ β) (n : ℕ), ιProj α (sing n) ⊓ ιProj β (sing n)
      have hU_ne_top : U ≠ ⊤ := by
        intro heq
        let Φ := liftFrameHom bMap
        have hΦU : Φ U = ⊥ := by
          simp only [U, map_iSup]
          refine iSup_eq_bot.mpr fun α => iSup_eq_bot.mpr fun β =>
            iSup_eq_bot.mpr fun hαβ => iSup_eq_bot.mpr fun n => ?_
          rw [map_inf]
          have hcompα : Φ (ιProj α (sing n)) = bElem α n := by
            have := DFunLike.congr_fun (liftFrameHom_comp bMap α) (sing n)
            simpa [bMap, sing] using this
          have hcompβ : Φ (ιProj β (sing n)) = bElem β n := by
            have := DFunLike.congr_fun (liftFrameHom_comp bMap β) (sing n)
            simpa [bMap, sing] using this
          rw [hcompα, hcompβ]
          exact bElem_disj_real hαβ n
        have hΦtop : Φ U = ⊤ := by rw [heq, map_top]
        exact bFrame_nontrivial (hΦU.symm.trans hΦtop)
      have hpt : ∀ pt : FrameHom PFrame Prop, pt U ↔ pt ⊤ := by
        intro pt
        refine ⟨fun _ => by rw [map_top]; trivial, fun _ => ?_⟩
        have hex : ∀ α : ℝ, ∃ n : ℕ, pt (ιProj α (sing n)) := by
          intro α
          have htop : (⊤ : Opens ℕ) = ⨆ n : ℕ, sing n := by
            apply Opens.ext; ext n; simp [sing]
          have h1 : pt (ιProj α (⨆ n : ℕ, sing n)) := by
            rw [← htop, map_top, map_top]
            trivial
          rw [map_iSup, map_iSup] at h1
          simpa [iSup_Prop_eq] using h1
        choose f hf using hex
        have hnotinj : ¬ Function.Injective f := by
          intro hinj
          have : Countable ℝ := hinj.countable
          exact Cardinal.not_countable_real Set.countable_univ
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        obtain ⟨α, β, hfαβ, hαβ⟩ := hnotinj
        have hle : ιProj α (sing (f α)) ⊓ ιProj β (sing (f α)) ≤ U :=
          le_iSup_of_le α (le_iSup_of_le β (le_iSup_of_le hαβ (le_iSup_of_le (f α) le_rfl)))
        refine OrderHomClass.mono pt hle ?_
        rw [map_inf]
        exact ⟨hf α, hfαβ ▸ hf β⟩
      exact hU_ne_top (hsp U ⊤ hpt)
