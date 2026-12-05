import OMAStatements.S_oeis_a325498

open OMA.S_oeis_a325498 in
theorem OMA.solution : type_of% @OMA.S_oeis_a325498.main := by
  rintro x y ⟨h, -, -, hz⟩
  refine ⟨by omega, not_lt.1 fun l => ?_⟩
  obtain ⟨d, _, _, _, _⟩ := (by decide : ∀ r < 6, ∃ d < 5, 0 < d ∧ (r+d)%2 ≠ 0 ∧ (r+d)%3 ≠ 0) (x%6) (x.mod_lt (by omega))
  exact hz (x+d) (by omega) (by omega) (by rw [Mem, selected, dif_pos (by omega)]; exact ⟨fun ⟨h, _⟩ => by omega, fun ⟨h, _⟩ => by omega⟩)
