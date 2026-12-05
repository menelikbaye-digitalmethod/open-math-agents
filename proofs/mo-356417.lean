import OMAStatements.S_mo_356417

open OMA.S_mo_356417 in
theorem OMA.solution : type_of% @OMA.S_mo_356417.main := by
  intro n0 h
  by_contra hn
  have key := h 10806 (by omega) {203, 215} {1, 421}
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp)
    (by simp [f])
  have : (203 : ℕ) ∈ ({1, 421} : Finset ℕ) := by rw [← key]; simp
  simp at this
