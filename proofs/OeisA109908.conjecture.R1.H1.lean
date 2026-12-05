import OMAReductions.R_OeisA109908_conjecture_R1

/-! Inline the square-discriminant witness in the supremum.
Credits: @xor2k for the original factor-witness proof (#26413),
and @Masselorc for the inline approach (#27096). -/

theorem OMA.solution : OMA.R_OeisA109908_conjecture_R1.H1 := by
  intro n p _ hp ⟨d, hd, hm, he⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = d + 2 * k := ⟨(n-d)/2, by omega⟩
  apply Finset.le_sup (f := id)
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, by simp; omega, ?_⟩, hp⟩
  rw [show d + 2*k - k = d+k by omega]
  have : p+1 = k*(d+k) := by nlinarith
  omega

