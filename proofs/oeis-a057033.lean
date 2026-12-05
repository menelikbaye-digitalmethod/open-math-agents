import OMAStatements.S_oeis_a057033

open OMA.S_oeis_a057033

theorem s (r i) : afterStages 1 r (i+1) = afterStages 0 r i + 1 := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => rw [afterStages, afterStages, ← ih]; congr 1; simp only [sourcePosition, Nat.add_zero, Nat.add_sub_add_right]; split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a057033.main := by
  rintro (_|k) h
  · omega
  · show afterStages 0 (k+1) k = afterStages 1 (k+2) (k+1) - 1
    rw [show afterStages 1 (k+2) (k+1) = afterStages 1 (k+1) (k+1) by simp [afterStages, sourcePosition], s]
    omega
