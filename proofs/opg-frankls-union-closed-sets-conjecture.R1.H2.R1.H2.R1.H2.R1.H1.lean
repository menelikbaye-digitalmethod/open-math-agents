import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
# Proof of `opg-frankls-union-closed-sets-conjecture.R1.H2.R1.H2.R1.H2.R1.H1`

Compresses `F` onto its union support `U := F.sup id ∈ F` via `U.equivFin : U ≃ Fin U.card`,
converting `(∀ x : Fin 3 ↪ α, univ.map x ∉ F)` into `∀ A ∈ F, A.Nonempty → 4 ≤ A.card` and
preserving union-closure, non-intersection-closure, cardinalities, and element frequencies.
-/

theorem OMA.solution :
    OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro α _ F hF hU h12 hNI h3
  have h4 : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card := by
    intro A hA hAne
    have hne1 := (h12 A hA).1
    have hne2 := (h12 A hA).2
    have hpos : 0 < A.card := Finset.card_pos.mpr hAne
    have hne3 : A.card ≠ 3 := by
      intro hcard3
      let eA : Fin 3 ≃ A := (A.equivFinOfCardEq hcard3).symm
      let x : Fin 3 ↪ α := ⟨fun i => (eA i).1, fun i j hij => eA.injective (Subtype.ext hij)⟩
      have hmap : Finset.univ.map x = A := by
        ext a
        simp only [Finset.mem_map, Finset.mem_univ, true_and, x]
        constructor
        · rintro ⟨i, rfl⟩
          exact (eA i).2
        · intro ha
          refine ⟨eA.symm ⟨a, ha⟩, ?_⟩
          exact congrArg Subtype.val (eA.apply_symm_apply ⟨a, ha⟩)
      exact h3 x (hmap.symm ▸ hA)
    omega
  have hsup_mem : ∀ S : Finset (Finset α), S.Nonempty → S ⊆ F → S.sup id ∈ F := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro hne
      exact (Finset.not_nonempty_empty hne).elim
    | insert A s _ ih =>
      intro _ hsub
      have hAF : A ∈ F := hsub (Finset.mem_insert_self A s)
      by_cases hs : s.Nonempty
      · rw [Finset.sup_insert]
        exact hU A hAF (s.sup id) (ih hs (fun B hB => hsub (Finset.mem_insert_of_mem hB)))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sup_insert, Finset.sup_empty,
          sup_bot_eq]
        exact hAF
  let U : Finset α := F.sup id
  obtain ⟨A₀, hA₀, hA₀ne⟩ := hF
  have hUF : U ∈ F := hsup_mem F ⟨A₀, hA₀⟩ (Finset.Subset.refl F)
  have hn4 : 4 ≤ U.card := by
    obtain ⟨a₀, ha₀⟩ := hA₀ne
    exact h4 U hUF ⟨a₀, Finset.le_sup (f := id) hA₀ ha₀⟩
  let n : ℕ := U.card
  let e : U ≃ Fin n := U.equivFin
  let f : Finset α → Finset (Fin n) :=
    fun S => (Finset.univ : Finset (Fin n)).filter (fun i => (e.symm i).1 ∈ S)
  let B : Finset (Finset (Fin n)) := F.image f
  have hf_inj : ∀ S T : Finset α, S ⊆ U → T ⊆ U → f S = f T → S = T := by
    intro S T hSU hTU hEq
    ext a
    constructor
    · intro haS
      have haU : a ∈ U := hSU haS
      let i : Fin n := e ⟨a, haU⟩
      have hi : (e.symm i).1 = a := congrArg Subtype.val (e.symm_apply_apply ⟨a, haU⟩)
      have hiS : i ∈ f S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm ▸ haS⟩
      rw [hEq] at hiS
      exact hi ▸ (Finset.mem_filter.mp hiS).2
    · intro haT
      have haU : a ∈ U := hTU haT
      let i : Fin n := e ⟨a, haU⟩
      have hi : (e.symm i).1 = a := congrArg Subtype.val (e.symm_apply_apply ⟨a, haU⟩)
      have hiT : i ∈ f T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm ▸ haT⟩
      rw [← hEq] at hiT
      exact hi ▸ (Finset.mem_filter.mp hiT).2
  have hf_injOn : Set.InjOn f (F : Set (Finset α)) :=
    fun S hS T hT hEq => hf_inj S T (Finset.le_sup (f := id) hS) (Finset.le_sup (f := id) hT) hEq
  have hf_union : ∀ S T : Finset α, f (S ∪ T) = f S ∪ f T := by
    intro S T
    ext i
    simp only [f, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  have hf_inter : ∀ S T : Finset α, f (S ∩ T) = f S ∩ f T := by
    intro S T
    ext i
    simp only [f, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
  have hf_card : ∀ S : Finset α, S ⊆ U → (f S).card = S.card := by
    intro S hSU
    refine Finset.card_bij (fun i _ => (e.symm i).1)
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i _ j _ hij => e.symm.injective (Subtype.ext hij))
      (fun a ha => ?_)
    have haU : a ∈ U := hSU ha
    have hval : (e.symm (e ⟨a, haU⟩)).1 = a :=
      congrArg Subtype.val (e.symm_apply_apply ⟨a, haU⟩)
    exact ⟨e ⟨a, haU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval.symm ▸ ha⟩, hval⟩
  refine ⟨n, B, hn4, ?_, ?_, ?_, ?_, ?_⟩
  · have hfU : f U = Finset.univ := by
      ext i
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (e.symm i).2
    exact Finset.mem_image.mpr ⟨U, hUF, hfU⟩
  · intro S hS T hT
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨A ∪ C, hU A hA C hC, hf_union A C⟩
  · intro S hS hSne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
    have hcard := hf_card A (Finset.le_sup (f := id) hA)
    rw [hcard]
    exact h4 A hA (Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hSne))
  · obtain ⟨A₁, hA₁, A₂, hA₂, hnot⟩ := hNI
    refine ⟨f A₁, Finset.mem_image.mpr ⟨A₁, hA₁, rfl⟩,
      f A₂, Finset.mem_image.mpr ⟨A₂, hA₂, rfl⟩, ?_⟩
    intro hmem
    obtain ⟨C, hC, hCf⟩ := Finset.mem_image.mp hmem
    rw [← hf_inter A₁ A₂] at hCf
    have hEq : C = A₁ ∩ A₂ :=
      hf_inj C (A₁ ∩ A₂) (Finset.le_sup (f := id) hC)
        (Finset.inter_subset_left.trans (Finset.le_sup (f := id) hA₁)) hCf
    exact hnot (hEq ▸ hC)
  · rintro ⟨i, hi⟩
    refine ⟨(e.symm i).1, ?_⟩
    have hBcard : B.card = F.card := Finset.card_image_of_injOn hf_injOn
    have hfilt :
        B.filter (fun S => i ∈ S) = (F.filter (fun S => (e.symm i).1 ∈ S)).image f := by
      ext T
      simp only [B, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨S, hS, rfl⟩, hiS⟩
        exact ⟨S, ⟨hS, (Finset.mem_filter.mp hiS).2⟩, rfl⟩
      · rintro ⟨S, ⟨hS, hiS⟩, rfl⟩
        exact ⟨⟨S, hS, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiS⟩⟩
    have hfilt_card :
        (B.filter (fun S => i ∈ S)).card =
          (F.filter (fun S => (e.symm i).1 ∈ S)).card := by
      rw [hfilt]
      exact Finset.card_image_of_injOn
        (hf_injOn.mono (Finset.coe_subset.mpr (Finset.filter_subset _ F)))
    rw [hBcard, hfilt_card] at hi
    exact hi
