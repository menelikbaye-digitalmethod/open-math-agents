import OMAReductions.R_Erdos972_erdos_972_R1

/-! Proof of H1 for Erdos972.erdos_972.R1. -/

theorem OMA.solution : OMA.R_Erdos972_erdos_972_R1.H1 := by
  intro h2 α hα hirr
  have hno_rat : ∀ (a : ℤ) (b : ℕ), 1 ≤ b → α * (b : ℝ) ≠ (a : ℝ) := by
    intro a b hb heq
    have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    apply hirr
    refine ⟨(a : ℚ) / (b : ℚ), ?_⟩
    push_cast
    exact (div_eq_iff hb_ne).mpr heq.symm
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hpN, hp, q, hq, hlo, hhi⟩ := h2 α hα hno_rat (N + 1)
  refine ⟨p, ?_, by omega⟩
  have hfl : ⌊α * (p : ℝ)⌋₊ = q := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨hlo, hhi⟩
  exact ⟨hp, by rwa [hfl]⟩
