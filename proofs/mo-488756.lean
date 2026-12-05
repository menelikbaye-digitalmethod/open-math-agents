import OMAStatements.S_mo_488756

open OMA.S_mo_488756

/-- Deleting a vertex from a subset requires only comparisons from the original set. -/
theorem fragmented_subset {α β} [DecidableEq α] [LE β] {w : α → α → β}
    {s t : Finset α} (h : Fragmented w s) (ht : t ⊆ s) : Fragmented w t := by
  induction h generalizing t with
  | empty =>
      rw [Finset.subset_empty.mp ht]
      exact .empty
  | @delete s v hv _ ih =>
      have he := Finset.erase_subset_erase v ht
      by_cases h : v ∈ t
      · exact .delete ⟨h, fun x hx a ha b hb hn => hv.2 x (he hx) a (he ha) b (he hb) hn⟩ (ih he)
      · simpa [Finset.erase_eq_of_notMem h] using ih he

theorem OMA.solution : type_of% @OMA.S_mo_488756.main := by
  intro α β _ _ w _ s a hs h
  exact hs (fragmented_subset h (Finset.subset_insert a s))
