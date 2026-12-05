import OMAStatements.S_oeis_a131853

open OMA.S_oeis_a131853

theorem k (n) : ((z n).re + 2 * (z n).im - n) % 5 = 0 := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rw [z]; split_ifs with h
  · simp [h]
  · have := ih (n/2) (by omega); dsimp only; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a131853.main := fun n h => by
  have := k n; rw [h] at this; simp at this; omega
