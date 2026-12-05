import OMAStatements.S_mo_369639

open OMA.S_mo_369639 Finset

theorem OMA.solution : type_of% @OMA.S_mo_369639.main := by
  intro v b B hv hsize hpair
  classical
  let atPoint (p : Fin v) := univ.filter fun i => p ∈ B i
  have memAt (p : Fin v) (i : Fin b) : i ∈ atPoint p ↔ p ∈ B i := by simp [atPoint]
  have count (p : Fin v) : (atPoint p).card = (v - 1) / 2 := by
    have cover : (atPoint p).biUnion (fun i => (B i).erase p) = univ.erase p := by
      ext q
      simp only [mem_biUnion, memAt, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨i, _, h, _⟩
        exact h
      · intro h
        obtain ⟨i, hi, _⟩ := hpair p q h.symm
        exact ⟨i, hi.1, h, hi.2⟩
    have disj : (atPoint p : Set (Fin b)).PairwiseDisjoint (fun i => (B i).erase p) := by
      intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro q hqi hqj
      obtain ⟨k, _, hu⟩ := hpair p q (mem_erase.mp hqi).1.symm
      exact hij ((hu i ⟨(memAt ..).mp hi,(mem_erase.mp hqi).2⟩).trans
        (hu j ⟨(memAt ..).mp hj,(mem_erase.mp hqj).2⟩).symm)
    have hcount := congrArg Finset.card cover
    rw [card_biUnion disj] at hcount
    have he (i) (hi : i ∈ atPoint p) : ((B i).erase p).card = 2 := by
      rw [card_erase_of_mem ((memAt ..).mp hi), hsize]
    rw [sum_congr rfl he] at hcount
    simp at hcount
    omega
  have inj {α : Type} (c : Fin b → α) (hc : proper B c) (p : Fin v) :
      Function.Injective (fun i : atPoint p => c i.val) := by
    intro i j he
    apply Subtype.ext
    by_contra hne
    exact (hc _ _ hne ⟨p, mem_inter.mpr ⟨(memAt ..).mp i.property, (memAt ..).mp j.property⟩⟩) he
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    let near (i : Fin b) := (B i).biUnion fun p => (atPoint p).erase i
    have degree (i : Fin b) : (near i).card ≤ 3 * ((v - 1) / 2 - 1) := by
      have h := card_biUnion_le_card_mul (B i) (fun p => (atPoint p).erase i)
        ((v - 1) / 2 - 1) (by
          intro p hp
          rw [card_erase_of_mem ((memAt ..).mpr hp), count])
      simpa [near, hsize] using h
    have neighbor {i j : Fin b} (hne : i ≠ j) (had : (B i ∩ B j).Nonempty) : j ∈ near i := by
      obtain ⟨p, hp⟩ := had
      obtain ⟨hi,hj⟩ := mem_inter.mp hp
      exact mem_biUnion.mpr ⟨p, hi, mem_erase.mpr ⟨hne.symm, (memAt ..).mpr hj⟩⟩
    have paint (s : Finset (Fin b)) : ∃ c : Fin b → ℕ, (∀ i ∈ s, c i ∈ L i) ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (B i ∩ B j).Nonempty → c i ≠ c j := by
      induction s using Finset.induction_on with
      | empty => exact ⟨fun _ => 0, by simp, by simp⟩
      | @insert a s ha ih =>
        obtain ⟨c, valid, diff⟩ := ih
        have lt : ((near a).image c).card < (L a).card := by
          rw [hL]
          exact Nat.lt_succ_of_le (Finset.card_image_le.trans (degree a))
        obtain ⟨z, hz, free⟩ := exists_mem_notMem_of_card_lt_card lt
        let c' (j : Fin b) := if j = a then z else c j
        have avoid {j} (hja : j ≠ a) (had : (B a ∩ B j).Nonempty) : z ≠ c j := by
          intro e
          exact free (mem_image.mpr ⟨j, neighbor hja.symm had, e.symm⟩)
        refine ⟨c', ?_, ?_⟩
        · intro j hj
          by_cases eq : j = a
          · simpa [c', eq] using hz
          · simpa [c', eq] using valid j ((mem_insert.mp hj).resolve_left eq)
        · intro i hi j hj hij had
          by_cases ia : i = a
          · subst i
            simpa [c', hij.symm] using avoid hij.symm had
          by_cases ja : j = a
          · subst j
            simpa [c', ia] using (avoid ia (by rwa [inter_comm])).symm
          simpa [c', ia, ja] using diff i ((mem_insert.mp hi).resolve_left ia)
            j ((mem_insert.mp hj).resolve_left ja) hij had
    obtain ⟨c, hmem, hd⟩ := paint univ
    exact ⟨c, fun i => hmem i (mem_univ _), fun i j => hd i (mem_univ _) j (mem_univ _)⟩
  · intro k hk
    have hex : ∃ c : Fin b → Fin k, proper B c := by
      rcases hk with h | h
      · exact h
      · obtain ⟨c, hm, hc⟩ := h (fun _ => range k) (by simp)
        refine ⟨fun i => ⟨c i, mem_range.mp (hm i)⟩, ?_⟩
        intro i j hij had eq
        exact hc i j hij had (congrArg Fin.val eq)
    obtain ⟨c, hc⟩ := hex
    have bound := Fintype.card_le_of_injective _ (inj c hc ⟨0, hv⟩)
    simpa [count] using bound
  · constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, fun p color => ?_⟩
      have bij := (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨inj c hc p, by simp [count]⟩
      obtain ⟨i, hi⟩ := bij.2 color
      refine ⟨i.val, ⟨(memAt ..).mp i.property, hi⟩, ?_⟩
      rintro j ⟨hj, hjc⟩
      exact congrArg Subtype.val (bij.1 (show c (⟨j,(memAt ..).mpr hj⟩ : atPoint p).val = c i.val from hjc.trans hi.symm))
    · rintro ⟨c, h⟩
      refine ⟨c, ?_⟩
      rintro i j hij ⟨p,hp⟩ he
      obtain ⟨k, _, hu⟩ := h p (c j)
      obtain ⟨hi,hj⟩ := mem_inter.mp hp
      exact hij ((hu i ⟨hi,he⟩).trans (hu j ⟨hj,rfl⟩).symm)
