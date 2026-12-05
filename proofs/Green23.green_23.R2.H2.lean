import OMAReductions.R_Green23_green_23_R2

-- Step Green23.green_23.R2.H2: hypothesis H2 of reduction Green23.green_23.R2
-- Credit: @Stackcalw
-- Reduction by @max-otc (PR 51864).

theorem OMA.solution : OMA.R_Green23_green_23_R2.H2 := by
  intro n b s hb h
  have hdvd : b ^ 2 ∣ s ^ 2 := Dvd.intro_left n h
  have hbs : b ∣ s := (Nat.pow_dvd_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hdvd
  obtain ⟨t, rfl⟩ := hbs
  refine ⟨t, ?_⟩
  have hb2 : 0 < b ^ 2 := by positivity
  apply Nat.eq_of_mul_eq_mul_right hb2
  rw [h]
  ring
-- (check re-run after the reduction merged)
