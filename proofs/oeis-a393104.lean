import OMAStatements.S_oeis_a393104

open OMA.S_oeis_a393104

private theorem cells_card (c : Cuboid) : (cells c).card = volume c.shape := by
  simp only [cells, Finset.card_product, Nat.card_Ico, Nat.add_sub_cancel_left]
  have h := Fintype.prod_equiv c.rotation (lengths c.shape ∘ c.rotation) (lengths c.shape)
    (fun _ => rfl)
  simpa [volume, Fin.prod_univ_succ, lengths, Function.comp_def, Nat.mul_assoc] using h

private def shapes : Finset Triple :=
  {(1,1,1), (1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3),
    (2,2,2), (2,2,3), (2,3,3), (3,3,3)}

set_option maxRecDepth 4096 in
private theorem mem_shapes {s : Triple} (h : validShape 3 s) : s ∈ shapes := by
  obtain ⟨x, y, z⟩ := s
  change 0 < x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ 3 at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hx : x ≤ 3 := by omega
  have hy : y ≤ 3 := by omega
  interval_cases x <;> interval_cases y <;> interval_cases z <;> decide

set_option maxRecDepth 4096 in
private theorem low_area_impossible : ¬ attainable 3 82 := by
  intro h
  obtain ⟨tiles, hvalid, hinj, hdis, hcover, hsurface⟩ := h
  let shape : Fin 5 → Triple := fun i => (tiles i).shape
  let used := Finset.univ.image shape
  have hused : used ∈ shapes.powersetCard 5 := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro s hs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact mem_shapes (hvalid i)
    · rw [Finset.card_image_of_injective _ hinj]
      decide
  have hvol : ∑ s ∈ used, volume s = 27 := by
    rw [Finset.sum_image (fun i _ j _ h => hinj h)]
    change (∑ i, volume (shape i)) = 27
    simp_rw [show ∀ i, volume (shape i) = (cells (tiles i)).card from
      fun i => (cells_card (tiles i)).symm]
    rw [← Finset.card_biUnion hdis, hcover]
    decide
  have ha : ∑ s ∈ used, surface s = 82 := by
    rw [Finset.sum_image (fun i _ j _ h => hinj h)]
    exact hsurface.symm
  have checked : ∀ S : shapes.powersetCard 5,
      (∑ s ∈ (S : Finset Triple), volume s) = 27 →
      (∑ s ∈ (S : Finset Triple), surface s) ≠ 82 := by decide
  exact checked ⟨used, hused⟩ hvol ha

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a393104.main) := by
  intro h
  have he : a 3 = 82 := by simpa [spiral] using h 3 (by decide)
  have hn : {v | attainable 3 v}.Nonempty := by
    by_contra hne
    have hempty : {v | attainable 3 v} = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    unfold a at he
    rw [hempty] at he
    simp at he
  exact low_area_impossible (he ▸ (Nat.sInf_mem hn : sInf {v | attainable 3 v} ∈ {v | attainable 3 v}))
