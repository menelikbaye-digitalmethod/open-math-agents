import OMAStatements.S_mo_281963

open OMA.S_mo_281963
open Set Topology

section

variable {Γ U F : Type*} [Group Γ] [TopologicalSpace U] [TopologicalSpace F]
variable (a : Γ →* U ≃ₜ U) (ρ : Γ →* F ≃ₜ F)

private theorem eq_baseMk {x y : U} : baseMk a x = baseMk a y ↔ ∃ g, a g x = y :=
  ⟨@Quotient.exact _ (orbit a) x y, @Quotient.sound _ (orbit a) x y⟩

private theorem eq_bundleMk {x y : U × F} :
    bundleMk a ρ x = bundleMk a ρ y ↔ ∃ g, diagonal a ρ g x = y :=
  ⟨@Quotient.exact _ (orbit (diagonal a ρ)) x y,
    @Quotient.sound _ (orbit (diagonal a ρ)) x y⟩

private theorem bundleMk_cont : Continuous (bundleMk a ρ) :=
  @continuous_quotient_mk' _ _ (orbit (diagonal a ρ))

private theorem bundleMk_open : IsOpenMap (bundleMk a ρ) := by
  intro s hs
  have hq : IsQuotientMap (bundleMk a ρ) :=
    @isQuotientMap_quotient_mk' _ _ (orbit (diagonal a ρ))
  rw [← hq.isOpen_preimage]
  have he : (bundleMk a ρ) ⁻¹' ((bundleMk a ρ) '' s) =
      ⋃ g : Γ, (diagonal a ρ g) '' s := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨g, hg⟩ := (eq_bundleMk a ρ).mp he
      exact ⟨g, y, hy, hg⟩
    · rintro ⟨g, y, hy, rfl⟩
      exact ⟨y, hy, (eq_bundleMk a ρ).mpr ⟨g, rfl⟩⟩
  rw [he]
  exact isOpen_iUnion (fun g => (diagonal a ρ g).isOpenMap _ hs)

private abbrev Pullback :=
  {z : U × Bundle a ρ // baseMk a z.1 = baseOf a ρ z.2}

private abbrev pull (x : U × F) : Pullback a ρ :=
  ⟨(x.1, bundleMk a ρ x), rfl⟩

private theorem deck_free (ha : LocalDeck a) {u : U} {g : Γ} (hg : a g u = u) : g = 1 := by
  obtain ⟨V, _, hu, hV⟩ := ha u
  exact hV u g hu (hg.symm ▸ hu)

private theorem pull_inj (ha : LocalDeck a) : Function.Injective (pull a ρ) := by
  intro x y he
  have hf : x.1 = y.1 := congrArg (fun z : Pullback a ρ => z.val.1) he
  have hs : bundleMk a ρ x = bundleMk a ρ y :=
    congrArg (fun z : Pullback a ρ => z.val.2) he
  obtain ⟨g, hg⟩ := (eq_bundleMk a ρ).mp hs
  have hg' : a g x.1 = x.1 := (congrArg Prod.fst hg).trans hf.symm
  have h1 := deck_free a ha hg'
  simpa [h1] using hg

private theorem pull_surj : Function.Surjective (pull a ρ) := by
  rintro ⟨⟨u, e⟩, he⟩
  induction e using Quotient.inductionOn' with
  | _ x =>
    change baseMk a u = baseMk a x.1 at he
    obtain ⟨g, hg⟩ := (eq_baseMk a).mp he.symm
    let y := diagonal a ρ g x
    refine ⟨y, Subtype.ext (Prod.ext hg ?_)⟩
    exact (eq_bundleMk a ρ).mpr ⟨g, rfl⟩ |>.symm

private theorem pull_open (ha : LocalDeck a) : IsOpenMap (pull a ρ) := by
  intro S hS
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨⟨u, x⟩, hmem, rfl⟩
  obtain ⟨V, W, hV, hW, hu, hx, hVW⟩ := isOpen_prod_iff.mp hS u x hmem
  obtain ⟨D, hD, huD, hsep⟩ := ha u
  let L := V ∩ D
  let R : Set (Pullback a ρ) :=
    Subtype.val ⁻¹' (L ×ˢ ((bundleMk a ρ) '' (L ×ˢ W)))
  refine ⟨R, ?_, ?_, ⟨⟨hu, huD⟩, ⟨(u, x), ⟨⟨hu, huD⟩, hx⟩, rfl⟩⟩⟩
  · intro p hp
    obtain ⟨hL, ⟨⟨v, w⟩, ⟨hv, hw⟩, hpq⟩⟩ := hp
    have hb : baseMk a v = baseMk a p.val.1 := by
      rw [p.property, ← hpq]
      rfl
    obtain ⟨g, hg⟩ := (eq_baseMk a).mp hb
    have hgv : a g v ∈ D := hg.symm ▸ hL.2
    have h1 := hsep v g hv.2 hgv
    have hvp : v = p.val.1 := by simpa [h1] using hg
    exact ⟨(v, w), hVW ⟨hv.1, hw⟩, Subtype.ext (Prod.ext hvp hpq)⟩
  · exact ((hV.inter hD).prod (bundleMk_open a ρ _ ((hV.inter hD).prod hW))).preimage
      continuous_subtype_val

private noncomputable def trivialize (ha : LocalDeck a) : (U × F) ≃ₜ Pullback a ρ :=
  (Equiv.ofBijective (pull a ρ) ⟨pull_inj a ρ ha, pull_surj a ρ⟩).toHomeomorphOfContinuousOpen
    ((continuous_fst.prodMk (bundleMk_cont a ρ)).subtype_mk _) (pull_open a ρ ha)

private theorem pull_trivialize_symm (ha : LocalDeck a) (p : Pullback a ρ) :
    pull a ρ ((trivialize a ρ ha).symm p) = p :=
  (trivialize a ρ ha).apply_symm_apply p

end

theorem OMA.solution : type_of% @OMA.S_mo_281963.main := by
  classical
  intro Γ U F T _ _ _ _ a ρ σ ha
  constructor
  · intro f ⟨hf, hover⟩
    let h (z : (U × F) × T) : U × F :=
      (trivialize a σ ha).symm
        ⟨(z.1.1, f (bundleMk a ρ z.1, z.2)), (hover (bundleMk a ρ z.1) z.2).symm⟩
    have hh : ∀ x t, pull a σ (h (x, t)) =
        ⟨(x.1, f (bundleMk a ρ x, t)), (hover (bundleMk a ρ x) t).symm⟩ :=
      fun x t => pull_trivialize_symm a σ ha _
    have hfirst (x : U × F) (t : T) : (h (x, t)).1 = x.1 :=
      congrArg (fun p : Pullback a σ => p.val.1) (hh x t)
    have hq : Descends a ρ σ h f :=
      fun x t => congrArg (fun p : Pullback a σ => p.val.2) (hh x t)
    refine ⟨h, ⟨⟨?_, hfirst, ?_⟩, hq⟩, ?_⟩
    · exact (trivialize a σ ha).symm.continuous.comp
        ((continuous_fst.fst.prodMk
          (hf.comp (((bundleMk_cont a ρ).comp continuous_fst).prodMk continuous_snd))).subtype_mk _)
    · intro g x t
      apply pull_inj a σ ha
      apply Subtype.ext
      apply Prod.ext
      · change (h (diagonal a ρ g x, t)).1 = a g (h (x, t)).1
        rw [hfirst, hfirst]
        rfl
      · change bundleMk a σ (h (diagonal a ρ g x, t)) =
          bundleMk a σ (diagonal a σ g (h (x, t)))
        rw [hq (diagonal a ρ g x) t,
          show bundleMk a ρ (diagonal a ρ g x) = bundleMk a ρ x
            from ((eq_bundleMk a ρ).mpr ⟨g, rfl⟩).symm]
        exact (hq x t).symm.trans ((eq_bundleMk a σ).mpr ⟨g, rfl⟩)
    · rintro h' ⟨⟨_, h'first, _⟩, h'q⟩
      funext z
      obtain ⟨x, t⟩ := z
      apply pull_inj a σ ha
      exact Subtype.ext (Prod.ext ((h'first x t).trans (hfirst x t).symm)
        ((h'q x t).trans (hq x t).symm))
  · intro h ⟨hh, hfirst, heq⟩
    let f (z : Bundle a ρ × T) : Bundle a σ :=
      Quotient.liftOn z.1 (fun x => bundleMk a σ (h (x, z.2))) (by
        rintro x y ⟨g, rfl⟩
        rw [heq]
        exact (eq_bundleMk a σ).mpr ⟨g, rfl⟩)
    have hq : Descends a ρ σ h f := fun _ _ => rfl
    refine ⟨f, ⟨⟨?_, ?_⟩, hq⟩, ?_⟩
    · let q : (U × F) × T → Bundle a ρ × T := Prod.map (bundleMk a ρ) id
      have hid : IsOpenMap (id : T → T) := by
        intro s hs
        simpa using hs
      have hqmap : IsQuotientMap q :=
        ((bundleMk_open a ρ).prodMap hid).isQuotientMap
          (((bundleMk_cont a ρ).comp continuous_fst).prodMk continuous_snd)
          ((show Function.Surjective (bundleMk a ρ) from Quotient.exists_rep).prodMap
            Function.surjective_id)
      exact hqmap.continuous_iff.mpr ((bundleMk_cont a σ).comp hh)
    · intro e t
      induction e using Quotient.inductionOn' with
      | _ x =>
        change baseMk a (h (x, t)).1 = baseMk a x.1
        rw [hfirst]
    · rintro f' ⟨_, hf'⟩
      funext z
      obtain ⟨e, t⟩ := z
      induction e using Quotient.inductionOn' with
      | _ x => exact (hf' x t).symm.trans (hq x t)
