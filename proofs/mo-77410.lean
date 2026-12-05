import OMAStatements.S_mo_77410

open OMA.S_mo_77410

private lemma exists_not_mem_span {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hinf : ¬ FiniteDimensional ℝ H) {A : Set H} (hA : A.Finite) :
    ∃ w : H, w ∉ Submodule.span ℝ A := by
  by_contra h
  push Not at h
  have htop : Submodule.span ℝ A = ⊤ := eq_top_iff.2 fun x _ => h x
  have hfin : Module.Finite ℝ (Submodule.span ℝ A) :=
    Module.Finite.span_of_finite ℝ hA
  rw [htop] at hfin
  exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := H)))

private lemma isPathConnected_compl_countable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hinf : ¬ FiniteDimensional ℝ H) {S : Set H} (hS : S.Countable) :
    IsPathConnected Sᶜ := by
  have hne : Sᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have huni : (Set.univ : Set H).Countable := hemp ▸ hS
    obtain ⟨w₀, hw₀⟩ := exists_not_mem_span hinf (Set.finite_empty : (∅ : Set H).Finite)
    have hw₀_ne : w₀ ≠ 0 := fun h0 => hw₀ (h0 ▸ Submodule.zero_mem _)
    have hinj : Function.Injective (fun t : ℝ => t • w₀) := smul_left_injective ℝ hw₀_ne
    have hR : (Set.univ : Set ℝ).Countable := by
      have : (fun t : ℝ => t • w₀) ⁻¹' (Set.univ : Set H) = Set.univ := rfl
      rw [← this]
      exact huni.preimage hinj
    exact Set.not_countable_univ hR
  refine ⟨hne.some, hne.some_mem, fun {v} hv => ?_⟩
  let u := hne.some
  have hu : u ∈ Sᶜ := hne.some_mem
  by_cases huv : u = v
  · subst huv
    exact JoinedIn.refl hu
  · obtain ⟨w₀, hw₀⟩ := exists_not_mem_span hinf (({u, v} : Set H).toFinite)
    obtain ⟨w₁, hw₁⟩ := exists_not_mem_span hinf (({u, v, w₀} : Set H).toFinite)
    let z : ℝ → H := fun t => w₀ + t • w₁
    let seg : H → ℝ → Set H := fun p t => (fun a : ℝ => (1 - a) • p + a • z t) '' Set.Ioc 0 1
    have h_disj : ∀ (p : H), p ∈ ({u, v} : Set H) →
        ∀ {t₁ t₂ : ℝ} {y : H}, y ∈ seg p t₁ → y ∈ seg p t₂ → t₁ = t₂ := by
      rintro p hp t₁ t₂ y ⟨a, ha, rfl⟩ ⟨b, hb, hy⟩
      have hp_uv : p ∈ Submodule.span ℝ ({u, v} : Set H) := Submodule.subset_span hp
      have hp_uvw : p ∈ Submodule.span ℝ ({u, v, w₀} : Set H) := by
        refine Submodule.subset_span ?_
        rcases hp with rfl | rfl <;> simp
      have hw0_uvw : w₀ ∈ Submodule.span ℝ ({u, v, w₀} : Set H) := by
        refine Submodule.subset_span ?_
        simp
      have h_alg : (a * t₁ - b * t₂) • w₁ = (b - a) • w₀ + (a - b) • p := by
        have h1 : (1 - a) • p + a • (w₀ + t₁ • w₁) = (1 - b) • p + b • (w₀ + t₂ • w₁) := hy.symm
        rw [smul_add, smul_add, smul_smul, smul_smul] at h1
        have hcoeff : (1 - b) - (1 - a) = a - b := by ring
        calc (a * t₁ - b * t₂) • w₁
            = (a * t₁) • w₁ - (b * t₂) • w₁ := sub_smul _ _ _
          _ = ((1 - a) • p + (a • w₀ + (a * t₁) • w₁)) - ((1 - a) • p + a • w₀) - (b * t₂) • w₁ := by
              abel
          _ = ((1 - b) • p + (b • w₀ + (b * t₂) • w₁)) - ((1 - a) • p + a • w₀) - (b * t₂) • w₁ := by
              rw [h1]
          _ = (b • w₀ - a • w₀) + ((1 - b) • p - (1 - a) • p) := by abel
          _ = (b - a) • w₀ + ((1 - b) - (1 - a)) • p := by rw [← sub_smul, ← sub_smul]
          _ = (b - a) • w₀ + (a - b) • p := by rw [hcoeff]
      have h_mem1 : (a * t₁ - b * t₂) • w₁ ∈ Submodule.span ℝ ({u, v, w₀} : Set H) := by
        rw [h_alg]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hw0_uvw) (Submodule.smul_mem _ _ hp_uvw)
      have h_coeff1 : a * t₁ - b * t₂ = 0 := by
        by_contra hne0
        have hw1_mem : w₁ ∈ Submodule.span ℝ ({u, v, w₀} : Set H) := by
          have := Submodule.smul_mem (Submodule.span ℝ ({u, v, w₀} : Set H))
            (a * t₁ - b * t₂)⁻¹ h_mem1
          rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at this
        exact hw₁ hw1_mem
      have h_alg2 : (a - b) • w₀ = (a - b) • p := by
        rw [h_coeff1, zero_smul] at h_alg
        rw [← sub_eq_zero]
        calc (a - b) • w₀ - (a - b) • p
            = -((b - a) • w₀ + (a - b) • p) := by
              rw [show a - b = -(b - a) by ring, neg_smul, show -(b - a) = a - b by ring]
              abel
          _ = -(0 : H) := by rw [← h_alg]
          _ = 0 := neg_zero
      have h_coeff2 : a - b = 0 := by
        by_contra hne0
        have hw0_mem : w₀ ∈ Submodule.span ℝ ({u, v} : Set H) := by
          have := Submodule.smul_mem (Submodule.span ℝ ({u, v} : Set H))
            (a - b)⁻¹ (h_alg2 ▸ Submodule.smul_mem _ (a - b) hp_uv)
          rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at this
        exact hw₀ hw0_mem
      have hab : a = b := sub_eq_zero.1 h_coeff2
      have ha_pos : a ≠ 0 := ne_of_gt ha.1
      rw [hab] at h_coeff1
      have : b * (t₁ - t₂) = 0 := by linear_combination h_coeff1
      rcases mul_eq_zero.1 this with hb0 | ht
      · exact absurd (hab ▸ hb0) ha_pos
      · exact sub_eq_zero.1 ht
    have h_bad_ct : ∀ p : H, p ∈ ({u, v} : Set H) →
        ({t : ℝ | (seg p t ∩ S).Nonempty}).Countable := by
      intro p hp
      have h_sub : {t : ℝ | (seg p t ∩ S).Nonempty} ⊆ ⋃ s ∈ S, {t : ℝ | s ∈ seg p t} := by
        rintro t ⟨s, hs_seg, hs_S⟩
        exact Set.mem_biUnion hs_S hs_seg
      refine Set.Countable.mono h_sub (hS.biUnion fun s _ => ?_)
      refine Set.Subsingleton.countable fun t₁ ht₁ t₂ ht₂ => h_disj p hp ht₁ ht₂
    have h_union_ct : ({t : ℝ | (seg u t ∩ S).Nonempty} ∪
        {t : ℝ | (seg v t ∩ S).Nonempty}).Countable :=
      (h_bad_ct u (by simp)).union (h_bad_ct v (by simp))
    have h_good_ne : ({t : ℝ | (seg u t ∩ S).Nonempty} ∪
        {t : ℝ | (seg v t ∩ S).Nonempty})ᶜ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
      exact Set.not_countable_univ (hemp ▸ h_union_ct)
    obtain ⟨t, ht⟩ := h_good_ne
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at ht
    have ht_u : ∀ a ∈ Set.Ioc (0 : ℝ) 1, (1 - a) • u + a • z t ∈ Sᶜ := by
      intro a ha hS_mem
      exact ht.1 ⟨(1 - a) • u + a • z t, ⟨a, ha, rfl⟩, hS_mem⟩
    have ht_v : ∀ a ∈ Set.Ioc (0 : ℝ) 1, (1 - a) • v + a • z t ∈ Sᶜ := by
      intro a ha hS_mem
      exact ht.2 ⟨(1 - a) • v + a • z t, ⟨a, ha, rfl⟩, hS_mem⟩
    let γ₁ : Path u (z t) :=
      { toFun := fun a => (1 - (a : ℝ)) • u + (a : ℝ) • z t
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    let γ₂ : Path v (z t) :=
      { toFun := fun a => (1 - (a : ℝ)) • v + (a : ℝ) • z t
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hγ₁ : ∀ a : unitInterval, γ₁ a ∈ Sᶜ := by
      intro a
      rcases eq_or_lt_of_le a.2.1 with h0 | hpos
      · have ha0 : (a : ℝ) = 0 := h0.symm
        simpa [γ₁, ha0] using hu
      · exact ht_u a ⟨hpos, a.2.2⟩
    have hγ₂ : ∀ a : unitInterval, γ₂ a ∈ Sᶜ := by
      intro a
      rcases eq_or_lt_of_le a.2.1 with h0 | hpos
      · have ha0 : (a : ℝ) = 0 := h0.symm
        simpa [γ₂, ha0] using hv
      · exact ht_v a ⟨hpos, a.2.2⟩
    have hj₁ : JoinedIn Sᶜ u (z t) := ⟨γ₁, hγ₁⟩
    have hj₂ : JoinedIn Sᶜ (z t) v := JoinedIn.symm ⟨γ₂, hγ₂⟩
    exact hj₁.trans hj₂

theorem OMA.solution : type_of% @OMA.S_mo_77410.main := by
  intro H X Y _ _ _ _ _ _ _ hinf e f hf_cont hf_bij
  let g : H → Y := f ∘ e.symm
  have hg_cont : Continuous g := hf_cont.comp e.symm.continuous
  have hg_bij : Function.Bijective g := hf_bij.comp e.symm.bijective
  have h_compl : ∀ C : Set Y, C.Countable → IsPathConnected Cᶜ ∧ IsConnected Cᶜ := by
    intro C hC
    have hS_ct : (g ⁻¹' C).Countable := hC.preimage hg_bij.injective
    have h_pc_H : IsPathConnected (g ⁻¹' C)ᶜ := isPathConnected_compl_countable hinf hS_ct
    have him : g '' (g ⁻¹' C)ᶜ = Cᶜ := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        obtain ⟨x, rfl⟩ := hg_bij.surjective y
        exact ⟨x, hy, rfl⟩
    have h_pc_Y : IsPathConnected Cᶜ := him ▸ h_pc_H.image' hg_cont.continuousOn
    exact ⟨h_pc_Y, h_pc_Y.isConnected⟩
  refine ⟨?_, h_compl⟩
  simpa using (h_compl ∅ Set.countable_empty).1
