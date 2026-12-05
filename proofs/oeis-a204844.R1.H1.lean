import OMAReductions.R_oeis_a204844_R1

-- Step oeis-a204844.R1.H1: hypothesis H1 of reduction oeis-a204844.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a204844 in
theorem OMA.solution : OMA.R_oeis_a204844_R1.H1 := by
  show 999331 ∈ S
  have hd : Nat.digits 10 999331 = [1, 3, 3, 9, 9, 9] := by norm_num
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i hi
    rw [hd] at hi ⊢
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> norm_num [List.rotate, Nat.ofDigits]
  · intro h
    have hp := h [1, 3, 9, 9, 9, 3] (by rw [hd]; decide)
    norm_num [Nat.ofDigits] at hp
