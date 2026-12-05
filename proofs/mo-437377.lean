import OMAStatements.S_mo_437377

open OMA.S_mo_437377

private theorem stage_lower (k i : ℕ) : 2*i + 1 ≤ stage k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [stage]
    have h := ih (i + i / (stage k (k+1) - 1))
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right i _)) 1).trans h

theorem OMA.solution : type_of% @OMA.S_mo_437377.main := by
  intro k hk i
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction t with
  | zero =>
    suffices ∀ j : Fin 11, stage 5 j.val = listed j from this i
    unfold listed
    decide +kernel
  | succ t ih =>
    rw [Nat.add_succ, stage]
    have h := stage_lower (5+t) (5+t+1)
    have hi : i.val < stage (5+t) (5+t+1) - 1 := by omega
    rw [Nat.div_eq_of_lt hi, Nat.add_zero]
    exact ih