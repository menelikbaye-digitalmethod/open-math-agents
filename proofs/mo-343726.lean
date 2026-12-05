import OMAStatements.S_mo_343726

open OMA.S_mo_343726 Set

/-- A meagre set can be avoided by requiring one dense open constraint at
each of the countably many rounds. Enlarge the enumeration by the whole
line so it also covers the case of an empty constraint family. -/
private theorem avoiding {D : Set ℝ} (hD : IsMeagre D) :
    ∃ G : ℕ → Set ℝ, (∀ n, IsOpen (G n) ∧ Dense (G n)) ∧ (⋂ n, G n) ⊆ Dᶜ := by
  obtain ⟨S, ho, hd, hc, hsub⟩ := mem_residual_iff.mp hD
  obtain ⟨G, hG⟩ := (hc.insert univ).exists_eq_range (insert_nonempty univ S)
  refine ⟨G, fun n => ?_, ?_⟩
  · have hn : G n ∈ insert univ S := hG ▸ mem_range_self n
    rcases mem_insert_iff.mp hn with h | h
    · rw [h]; exact ⟨isOpen_univ, dense_univ⟩
    · exact ⟨ho _ h, hd _ h⟩
  · intro x hx
    apply hsub
    intro V hV
    have hm : V ∈ range G := hG ▸ mem_insert_of_mem _ hV
    obtain ⟨n, rfl⟩ := hm
    exact mem_iInter.mp hx n

theorem OMA.solution : type_of% @OMA.S_mo_343726.main := by
  intro B D denseB undetermined meagre
  refine ⟨denseB.mono subset_union_left, ?_, ?_⟩
  · rintro ⟨first, s, legal, win⟩
    apply undetermined.1
    refine ⟨first, s, legal, fun b hfirst hsteps hpoint => ?_⟩
    obtain ⟨x, hx, hb⟩ := hpoint
    exact win b hfirst hsteps ⟨x, Or.inl hx, hb⟩
  · rintro ⟨s, legal, win⟩
    apply undetermined.2
    obtain ⟨G, hG, outside⟩ := avoiding meagre
    let narrow (n : ℕ) (U : Move) : Move :=
      ⟨U.val ∩ G n, U.property.1.inter (hG n).1,
        (hG n).2.inter_open_nonempty U.val U.property.1 U.property.2⟩
    let simulated : Strategy := fun n h U =>
      s n (fun i => narrow i.val (h i)) (narrow n U)
    refine ⟨simulated, ?_, ?_⟩
    · intro n h U
      exact (legal n _ (narrow n U)).trans inter_subset_left
    · intro a steps
      let smaller := fun n => narrow n (a n)
      have allowed (n : ℕ) : (smaller (n+1)).val ⊆ (reply s smaller n).val :=
        inter_subset_left.trans (steps n)
      obtain ⟨x, hx, all⟩ := win smaller allowed
      have off : x ∉ D := outside (mem_iInter.mpr fun n =>
        (legal n _ (smaller n) (all n)).2)
      exact ⟨x, hx.resolve_right off, all⟩
