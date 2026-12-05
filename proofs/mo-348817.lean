import OMAStatements.S_mo_348817

open OMA.S_mo_348817 Set

private lemma part1 (X : Type*) (K : Set (Set X)) (huniv : univ ∈ K) :
    (∃ t : TopologicalSpace X, ∀ A, @IsCompact X t A ↔ A ∈ K) ↔
      ∃ C ⊆ K, ClosedCore C ∧ ∀ A, A ∈ K ↔ FiniteWitness C A := by
  constructor
  · rintro ⟨t, ht⟩
    letI : TopologicalSpace X := t
    let C : Set (Set X) := {U : Set X | IsClosed U}
    have huniv_comp : IsCompact (univ : Set X) := (ht univ).mpr huniv
    refine ⟨C, ?_, ?_, ?_⟩
    · intro U hU
      exact (ht U).mp (huniv_comp.of_isClosed_subset hU (subset_univ U))
    · refine ⟨isClosed_empty, isClosed_univ, fun U hU V hV => hU.union hV, fun D hD => ?_⟩
      exact isClosed_sInter fun U hU => hD hU
    · intro A
      rw [← ht A]
      constructor
      · intro hA D hD hempty
        have h := hA.elim_finite_subfamily_closed (fun U : D => (U : Set X))
          (fun U => hD U.2) (by
            have : (⋂ U : D, (U : Set X)) = ⋂₀ D := by
              ext x; simp [mem_sInter]
            rw [this]; exact hempty)
        obtain ⟨tF, htF⟩ := h
        classical
        refine ⟨tF.image Subtype.val, ?_, ?_⟩
        · intro U hU
          obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU
          exact V.2
        · have : ⋂₀ (↑(tF.image Subtype.val) : Set (Set X)) = ⋂ i ∈ tF, (i : Set X) := by
            ext x; simp [mem_sInter]
          rw [this]
          exact htF
      · intro hfw
        rw [isCompact_iff_finite_subfamily_closed]
        intro ι Z hZc hempty
        let D : Set (Set X) := range Z
        have hD : D ⊆ C := by
          rintro _ ⟨i, rfl⟩
          exact hZc i
        have hAinter : A ∩ ⋂₀ D = ∅ := by
          have : ⋂₀ D = ⋂ i, Z i := by ext x; simp [D, mem_sInter]
          rw [this]; exact hempty
        obtain ⟨F, hFD, hFA⟩ := hfw D hD hAinter
        classical
        have hpick : ∀ U ∈ F, ∃ i : ι, Z i = U := fun U hU => hFD hU
        let tF : Finset ι := F.attach.image fun U => Classical.choose (hpick U.1 U.2)
        refine ⟨tF, ?_⟩
        have hsub : (⋂ i ∈ tF, Z i) ⊆ ⋂₀ (↑F : Set (Set X)) := by
          intro x hx
          rw [mem_sInter]
          intro U hUF
          have hi : Classical.choose (hpick U hUF) ∈ tF :=
            Finset.mem_image.mpr ⟨⟨U, hUF⟩, Finset.mem_attach _ _, rfl⟩
          have hx' := mem_iInter₂.mp hx _ hi
          rwa [Classical.choose_spec (hpick U hUF)] at hx'
        exact eq_empty_of_subset_empty (hFA ▸ inter_subset_inter_right A hsub)
  · rintro ⟨C, _, ⟨hC_empty, hC_univ, hC_union, hC_sInter⟩, hK⟩
    let t : TopologicalSpace X :=
      { IsOpen := fun U => Uᶜ ∈ C
        isOpen_univ := by simpa using hC_empty
        isOpen_inter := fun U V hU hV => by
          rw [compl_inter]
          exact hC_union _ hU _ hV
        isOpen_sUnion := fun S hS => by
          rw [compl_sUnion]
          apply hC_sInter
          rintro _ ⟨U, hU, rfl⟩
          exact hS U hU }
    refine ⟨t, fun A => ?_⟩
    letI : TopologicalSpace X := t
    have hclosed_iff : ∀ U : Set X, IsClosed U ↔ U ∈ C := by
      intro U
      rw [← isOpen_compl_iff]
      change Uᶜᶜ ∈ C ↔ U ∈ C
      rw [compl_compl]
    rw [hK A]
    constructor
    · intro hA D hD hempty
      have h := hA.elim_finite_subfamily_closed (fun U : D => (U : Set X))
        (fun U => (hclosed_iff U.1).mpr (hD U.2)) (by
          have : (⋂ U : D, (U : Set X)) = ⋂₀ D := by ext x; simp [mem_sInter]
          rw [this]; exact hempty)
      obtain ⟨tF, htF⟩ := h
      classical
      refine ⟨tF.image Subtype.val, ?_, ?_⟩
      · intro U hU
        obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU
        exact V.2
      · have : ⋂₀ (↑(tF.image Subtype.val) : Set (Set X)) = ⋂ i ∈ tF, (i : Set X) := by
          ext x; simp [mem_sInter]
        rw [this]
        exact htF
    · intro hfw
      rw [isCompact_iff_finite_subfamily_closed]
      intro ι Z hZc hempty
      let D : Set (Set X) := range Z
      have hD : D ⊆ C := by
        rintro _ ⟨i, rfl⟩
        exact (hclosed_iff (Z i)).mp (hZc i)
      have hAinter : A ∩ ⋂₀ D = ∅ := by
        have : ⋂₀ D = ⋂ i, Z i := by ext x; simp [D, mem_sInter]
        rw [this]; exact hempty
      obtain ⟨F, hFD, hFA⟩ := hfw D hD hAinter
      classical
      have hpick : ∀ U ∈ F, ∃ i : ι, Z i = U := fun U hU => hFD hU
      let tF : Finset ι := F.attach.image fun U => Classical.choose (hpick U.1 U.2)
      refine ⟨tF, ?_⟩
      have hsub : (⋂ i ∈ tF, Z i) ⊆ ⋂₀ (↑F : Set (Set X)) := by
        intro x hx
        rw [mem_sInter]
        intro U hUF
        have hi : Classical.choose (hpick U hUF) ∈ tF :=
          Finset.mem_image.mpr ⟨⟨U, hUF⟩, Finset.mem_attach _ _, rfl⟩
        have hx' := mem_iInter₂.mp hx _ hi
        rwa [Classical.choose_spec (hpick U hUF)] at hx'
      exact eq_empty_of_subset_empty (hFA ▸ inter_subset_inter_right A hsub)

private lemma part2 (X : Type*) (t : TopologicalSpace X)
    (huniv : @IsCompact X t univ)
    (hchar : ∀ A : Set X, @IsCompact X t A → A.Finite ∨ A = univ) :
    ∀ A : Set X, @IsCompact X t A := by
  letI : TopologicalSpace X := t
  have hopen_cofinite : ∀ U : Set X, IsOpen U → U.Nonempty → Uᶜ.Finite := by
    intro U hU hUne
    have hcomp : IsCompact Uᶜ := huniv.of_isClosed_subset hU.isClosed_compl (subset_univ _)
    rcases hchar Uᶜ hcomp with hfin | hall
    · exact hfin
    · exfalso
      obtain ⟨x, hx⟩ := hUne
      have : x ∈ Uᶜ := hall.symm ▸ mem_univ x
      exact this hx
  intro A
  rw [isCompact_iff_finite_subcover]
  intro ι U hUopen hAcov
  by_cases hAempty : A = ∅
  · subst hAempty
    exact ⟨∅, by simp⟩
  · obtain ⟨x₀, hx₀A⟩ := nonempty_iff_ne_empty.mpr hAempty
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hAcov hx₀A)
    have hcofin : (U i₀)ᶜ.Finite := hopen_cofinite (U i₀) (hUopen i₀) ⟨x₀, hi₀⟩
    have hdiff_fin : (A \ U i₀).Finite := hcofin.subset (fun _ hx => hx.2)
    classical
    have hpick : ∀ x ∈ A \ U i₀, ∃ i : ι, x ∈ U i := fun x hx =>
      mem_iUnion.mp (hAcov hx.1)
    let F_rem : Finset ι := hdiff_fin.toFinset.attach.image fun x =>
      Classical.choose (hpick x.1 (hdiff_fin.mem_toFinset.mp x.2))
    refine ⟨insert i₀ F_rem, fun x hxA => ?_⟩
    by_cases hx0 : x ∈ U i₀
    · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hx0⟩
    · have hxdiff : x ∈ A \ U i₀ := ⟨hxA, hx0⟩
      have hi : Classical.choose (hpick x hxdiff) ∈ insert i₀ F_rem :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨x, hdiff_fin.mem_toFinset.mpr hxdiff⟩, Finset.mem_attach _ _, rfl⟩)
      exact mem_iUnion₂.mpr ⟨_, hi, Classical.choose_spec (hpick x hxdiff)⟩

private lemma part3 :
    ¬ ∃ t : TopologicalSpace ℕ, ∀ A : Set ℕ, @IsCompact ℕ t A ↔ A.Finite ∨ A = univ := by
  rintro ⟨t, ht⟩
  have huniv : @IsCompact ℕ t univ := (ht univ).mpr (Or.inr rfl)
  have hall := part2 ℕ t huniv (fun A hA => (ht A).mp hA)
  let E : Set ℕ := {n : ℕ | Even n}
  have hE := (ht E).mp (hall E)
  rcases hE with hfin | hunivE
  · have hinf : E.Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k)
        (fun a b h => by dsimp only at h; omega) (fun k => ⟨k, by omega⟩)
    exact hinf hfin
  · have h1 : (1 : ℕ) ∈ E := hunivE.symm ▸ mem_univ 1
    rcases h1 with ⟨k, hk⟩
    omega

private lemma part4 (X : Type*) (t : TopologicalSpace X) :
    ∃ t' : TopologicalSpace (Option X),
      ∀ A : Set (Option X),
        @IsCompact (Option X) t' A ↔ none ∈ A ∨ @IsCompact X t (Option.some ⁻¹' A) := by
  letI : TopologicalSpace X := t
  let t' : TopologicalSpace (Option X) :=
    { IsOpen := fun U => U = univ ∨ (none ∉ U ∧ IsOpen (Option.some ⁻¹' U))
      isOpen_univ := Or.inl rfl
      isOpen_inter := fun U V hU hV => by
        rcases hU with rfl | ⟨hUn, hUo⟩
        · simpa using hV
        · rcases hV with rfl | ⟨hVn, hVo⟩
          · simpa using Or.inr ⟨hUn, hUo⟩
          · exact Or.inr ⟨fun h => hUn h.1, hUo.inter hVo⟩
      isOpen_sUnion := fun S hS => by
        by_cases hunivS : univ ∈ S
        · left
          exact eq_univ_of_univ_subset (subset_sUnion_of_mem hunivS)
        · right
          refine ⟨?_, ?_⟩
          · rintro ⟨U, hUS, hnoneU⟩
            rcases hS U hUS with rfl | ⟨hUn, _⟩
            · exact hunivS hUS
            · exact hUn hnoneU
          · rw [preimage_sUnion]
            refine isOpen_biUnion fun U hUS => ?_
            rcases hS U hUS with rfl | ⟨_, hUo⟩
            · exact absurd hUS hunivS
            · exact hUo }
  refine ⟨t', fun A => ?_⟩
  constructor
  · intro hA
    by_cases hnone : none ∈ A
    · exact Or.inl hnone
    · right
      rw [isCompact_iff_finite_subcover]
      intro ι U hUopen hcov
      let V : ι → Set (Option X) := fun i => Option.some '' U i
      have hVopen : ∀ i, @IsOpen (Option X) t' (V i) := by
        intro i
        right
        refine ⟨?_, ?_⟩
        · rintro ⟨x, _, h⟩; cases h
        · have : Option.some ⁻¹' (Option.some '' U i) = U i :=
            preimage_image_eq _ (Option.some_injective X)
          rw [this]
          exact hUopen i
      have hAcov : A ⊆ ⋃ i, V i := by
        intro y hyA
        cases y with
        | none => exact absurd hyA hnone
        | some x =>
            obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hyA)
            exact mem_iUnion.mpr ⟨i, ⟨x, hi, rfl⟩⟩
      obtain ⟨F, hF⟩ := (@isCompact_iff_finite_subcover (Option X) t' A).mp hA V hVopen hAcov
      refine ⟨F, fun x hx => ?_⟩
      obtain ⟨i, hiF, ⟨x', hx', heq⟩⟩ := mem_iUnion₂.mp (hF hx)
      cases heq
      exact mem_iUnion₂.mpr ⟨i, hiF, hx'⟩
  · intro h
    rw [@isCompact_iff_finite_subcover (Option X) t' A]
    intro ι V hVopen hAcov
    by_cases hex_univ : ∃ i : ι, V i = univ
    · obtain ⟨i, hi⟩ := hex_univ
      refine ⟨{i}, fun y _ => mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i, hi.symm ▸ mem_univ y⟩⟩
    · push Not at hex_univ
      have hV_no_none : ∀ i : ι, none ∉ V i ∧ IsOpen (Option.some ⁻¹' V i) := fun i =>
        (hVopen i).resolve_left (hex_univ i)
      rcases h with hnone | hcompX
      · exfalso
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hAcov hnone)
        exact (hV_no_none i).1 hi
      · have hXcov : Option.some ⁻¹' A ⊆ ⋃ i, Option.some ⁻¹' V i := by
          intro x hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp (hAcov hx)
          exact mem_iUnion.mpr ⟨i, hi⟩
        obtain ⟨F, hF⟩ := isCompact_iff_finite_subcover.mp hcompX
          (fun i => Option.some ⁻¹' V i) (fun i => (hV_no_none i).2) hXcov
        refine ⟨F, fun y hyA => ?_⟩
        cases y with
        | none =>
            exfalso
            obtain ⟨i, hi⟩ := mem_iUnion.mp (hAcov hyA)
            exact (hV_no_none i).1 hi
        | some x =>
            obtain ⟨i, hiF, hxi⟩ := mem_iUnion₂.mp (hF hyA)
            exact mem_iUnion₂.mpr ⟨i, hiF, hxi⟩

theorem OMA.solution : type_of% @OMA.S_mo_348817.main :=
  ⟨part1, part2, part3, part4⟩
