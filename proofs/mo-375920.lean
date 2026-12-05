import OMAStatements.S_mo_375920

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_375920.main := by
  intro n w _ bound ⟨k,hk⟩
  have cover (m : ℕ) (hm : m≤n) (s : ℕ) (hs : s≤∑ j ∈ range m,w j) :
      ∃ A ⊆ range m, ∑ j ∈ A,w j=s := by
    induction m generalizing s with
    | zero => exact ⟨∅,empty_subset _,by simp at hs ⊢;omega⟩
    | succ m ih =>
      rw [sum_range_succ] at hs
      by_cases small : s < w m
      · have := bound m hm
        obtain ⟨A,h,e⟩ := ih (by omega) s (by omega)
        exact ⟨A,h.trans (range_mono (by omega)),e⟩
      obtain ⟨A,h,e⟩ := ih (by omega) (s-w m) (by omega)
      refine ⟨insert m A,?_,?_⟩
      · rw [range_add_one];exact insert_subset_insert _ h
      · rw [sum_insert (fun z => (lt_irrefl m) (mem_range.mp (h z))),e];omega
  obtain ⟨A,h,e⟩ := cover n le_rfl k (by omega)
  exact ⟨A,h,by have := sum_sdiff h (f:=w);omega⟩
