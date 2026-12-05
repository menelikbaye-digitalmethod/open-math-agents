import OMAStatements.S_mo_487846

open OMA.S_mo_487846 in
theorem OMA.solution : type_of% @OMA.S_mo_487846.main := by
  classical
  intro m n k _
  let unused (e : Fin n ↪ Fin m) := (Finset.univ.map e)ᶜ
  let rest (e : Fin n ↪ Fin m) := Fintype.piFinset
    (fun _ : Fin n => (unused e).powersetCard (k - 1))
  let extend (e : Fin n ↪ Fin m) := (rest e).image
    (fun t (i : Fin n) => insert (e i) (t i))
  have cover : success m n k ⊆ Finset.univ.biUnion extend := by
    intro a ha
    obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ha
    choose x hx unique using hp
    have hinj : Function.Injective x := by
      intro i j h
      by_contra hne
      exact unique i j (Ne.symm hne) (h ▸ hx j)
    let e : Fin n ↪ Fin m := ⟨x, hinj⟩
    refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨fun i => (a i).erase (x i), Fintype.mem_piFinset.mpr ?_, ?_⟩⟩
    · intro i
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro z hz
        apply Finset.mem_compl.mpr
        intro hz'
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz'
        by_cases he : j = i
        · subst j
          exact (Finset.mem_erase.mp hz).1 rfl
        · exact unique j i (Ne.symm he) (Finset.mem_erase.mp hz).2
      · rw [Finset.card_erase_of_mem (hx i)]
        exact congrArg (fun u : ℕ => u - 1)
          (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp ht i)).2
    · funext i
      exact Finset.insert_erase (hx i)
  have H : (success m n k).card ≤ m.descFactorial n * ((m-n).choose (k-1))^n := by
    apply (Finset.card_le_card cover).trans
    have est := Finset.card_biUnion_le_card_mul Finset.univ extend
      (((m-n).choose (k-1))^n) (by
        intro e _
        apply Finset.card_image_le.trans
        simp [rest, unused, Finset.card_compl])
    simpa [Fintype.card_embedding_eq] using est
  have cardChoices : (choices m n k).card = (m.choose k)^n := by simp [choices]
  rw [cardChoices]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast H
