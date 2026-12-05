import OMAReductions.R_oeis_a303691_R1

theorem OMA.solution : OMA.R_oeis_a303691_R1.H1 := by
  intro p hp400 hp hgt
  have h : ∀ q : Fin 401, q.val.Prime → 2 < q.val →
      ∃ i ∈ Finset.range 9, ∃ j ∈ Finset.range 6,
        2 ^ i * 3 ^ j < q.val ∧ (q.val - 2 ^ i * 3 ^ j).Prime := by
    decide +kernel
  obtain ⟨i, _, j, _, hlt, hpr⟩ := h ⟨p, by omega⟩ hp hgt
  exact ⟨i, j, hlt, hpr⟩
