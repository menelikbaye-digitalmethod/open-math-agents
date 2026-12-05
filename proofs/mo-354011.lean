import OMAStatements.S_mo_354011

open OMA.S_mo_354011

private theorem count_project {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (X : Finset α) (hc : unionClosed F) :
    (project F X).card = F.card - (F \ representatives F X).card := by
  classical
  have getRep {S : Finset α} (hs : S ∈ F) :
      ∃ T ∈ representatives F X, T \ X = S \ X := by
    let fiber := F.filter fun T => T \ X = S \ X
    obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image fiber Finset.card
      ⟨S, Finset.mem_filter.2 ⟨hs,rfl⟩⟩
    obtain ⟨hTF,hTX⟩ := Finset.mem_filter.1 hT
    refine ⟨T, Finset.mem_filter.2 ⟨hTF, ?_⟩, hTX⟩
    intro U hUF hUX
    have hU : T ∪ U ∈ fiber := Finset.mem_filter.2
      ⟨hc T hTF U hUF, by rw [Finset.union_sdiff_distrib, hUX]; simpa using hTX⟩
    have heq : T = T ∪ U := Finset.eq_of_subset_of_card_le Finset.subset_union_left (hmax _ hU)
    rw [heq]
    exact Finset.subset_union_right
  have hsub : representatives F X ⊆ F := Finset.filter_subset _ _
  have himage : (representatives F X).image (fun S => S \ X) = project F X := by
    ext Z
    constructor
    · intro h
      obtain ⟨S,hS,rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_image_of_mem _ (hsub hS)
    · intro h
      obtain ⟨S,hS,rfl⟩ := Finset.mem_image.1 h
      obtain ⟨T,hT,hTX⟩ := getRep hS
      exact Finset.mem_image.2 ⟨T,hT,hTX⟩
  have hinj : Set.InjOn (fun S : Finset α => S \ X) (representatives F X : Set (Finset α)) := by
    intro A hA B hB h
    have ha := Finset.mem_filter.1 (show A ∈ representatives F X from hA)
    have hb := Finset.mem_filter.1 (show B ∈ representatives F X from hB)
    exact Finset.Subset.antisymm (hb.2 A ha.1 h) (ha.2 B hb.1 h.symm)
  have hcount := Finset.card_sdiff_add_card_eq_card hsub
  rw [← himage, Finset.card_image_of_injOn hinj]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_354011.main := by
  intro α eq F X hc
  refine ⟨count_project F X hc, ?_⟩
  intro x hx
  have hclosed : unionClosed (containing F x) := by
    intro A hA B hB
    obtain ⟨hAF,hAx⟩ := Finset.mem_filter.1 hA
    obtain ⟨hBF,_⟩ := Finset.mem_filter.1 hB
    exact Finset.mem_filter.2 ⟨hc A hAF B hBF, Finset.mem_union_left _ hAx⟩
  have mem_same {A B : Finset α} (h : A \ X = B \ X) : x ∈ A ↔ x ∈ B := by
    have hx' : x ∈ A \ X ↔ x ∈ B \ X := by rw [h]
    simpa [hx] using hx'
  have hproj : project (containing F x) X = containing (project F X) x := by
    ext Y
    simp only [project, containing, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨S, ⟨hS,hxS⟩, rfl⟩
      exact ⟨⟨S,hS,rfl⟩, Finset.mem_sdiff.2 ⟨hxS,hx⟩⟩
    · rintro ⟨⟨S,hS,rfl⟩,hxS⟩
      exact ⟨S,⟨hS,(Finset.mem_sdiff.1 hxS).1⟩,rfl⟩
  have hrep : representatives (containing F x) X = containing (representatives F X) x := by
    classical
    ext S
    simp only [representatives, containing, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hSF,hxS⟩,hmax⟩
      refine ⟨⟨hSF, ?_⟩,hxS⟩
      intro T hTF hTX
      exact hmax T ⟨hTF,(mem_same hTX).2 hxS⟩ hTX
    · rintro ⟨⟨hSF,hmax⟩,hxS⟩
      exact ⟨⟨hSF,hxS⟩, fun T hT hTX => hmax T hT.1 hTX⟩
  have hdiscard : containing F x \ containing (representatives F X) x =
      containing (F \ representatives F X) x := by
    ext S
    simp only [containing, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have h := count_project (containing F x) X hclosed
  rwa [hproj, hrep, hdiscard] at h