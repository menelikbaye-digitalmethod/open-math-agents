import OMAReductions.R_Erdos338_erdos_338_variants_triangular_R1
theorem OMA.solution : OMA.R_Erdos338_erdos_338_variants_triangular_R1.H2 := by
  intro h
  have ⟨N, H⟩ := h.exists_forall_of_atTop
  have ⟨S, A, c, s⟩ := H (9 * N + 5) (by omega)
  have t : ∀ x ∈ S, x % 3 = 0 ∨ x % 9 = 1 := fun x m => by
    obtain ⟨k, rfl⟩ := A x m
    dsimp only
    have := k.mul_mod (k + 1) 18
    have := k.mod_lt (by omega : 18 > 0)
    interval_cases h : k % 18 <;> omega
  rcases S with ⟨_ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp at * <;> omega
