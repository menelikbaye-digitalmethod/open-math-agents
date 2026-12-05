import OMAReductions.R_oeis_a188861_R1

-- Step oeis-a188861.R1.H1
-- Credit: @faddat

theorem OMA.solution : OMA.R_oeis_a188861_R1.H1 := by
  unfold OMA.R_oeis_a188861_R1.H1 OMA.S_oeis_a188861.a
  rw [Finset.filter_true_of_mem]
  · simp
  · rintro x - ⟨i, j, hij, -⟩
    have hi := i.isLt
    have hj := j.isLt
    omega
