import OMAStatements.S_mo_304470
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_304470.main := by
  intro X _ hinf hanti hT2
  letI := OMA.S_mo_304470.orderTop X
  have key : ∀ U : Set X, IsOpen U → U = ∅ ∨ Uᶜ.Finite := by
    intro U hU
    induction hU with
    | basic s hs =>
      right
      rcases hs with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · apply (Set.finite_singleton x).subset
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hy
        by_contra hne
        exact hanti x y (Ne.symm hne) hy
      · apply (Set.finite_singleton x).subset
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hy
        by_contra hne
        exact hanti y x hne hy
    | univ => right; simp
    | inter s t _ _ ihs iht =>
      rcases ihs with h | h
      · left; rw [h, Set.empty_inter]
      rcases iht with h' | h'
      · left; rw [h', Set.inter_empty]
      · right; rw [Set.compl_inter]; exact h.union h'
    | sUnion S _ ih =>
      by_cases hall : ∀ s ∈ S, s = ∅
      · left; exact Set.sUnion_eq_empty.mpr hall
      · right
        push_neg at hall
        obtain ⟨s, hs, hne⟩ := hall
        rcases ih s hs with h | h
        · exact absurd h hne.ne_empty
        · exact h.subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hs))
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  rcases key U hU with h | h
  · rw [h] at hxU; exact hxU
  rcases key V hV with h' | h'
  · rw [h'] at hyV; exact hyV
  have : (Set.univ : Set X).Finite := by
    have e : (Set.univ : Set X) = Uᶜ ∪ Vᶜ := by
      rw [← Set.compl_inter, Set.disjoint_iff_inter_eq_empty.mp hUV, Set.compl_empty]
    rw [e]; exact h.union h'
  exact Set.infinite_univ this
