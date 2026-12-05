import OMAStatements.S_oeis_a005867

open OMA.S_oeis_a005867

private theorem nth_pos (k : ℕ) : Nat.nth (fun m => 0 < m) k = k + 1 := by
  have hc (n : ℕ) : Nat.count (fun m => 0 < m) (n + 1) = n := by
    induction n with
    | zero => simp [Nat.count_succ]
    | succ n ih =>
      rw [Nat.count_succ]
      simp [ih]
  rw [← Nat.nth_count (p := fun m => 0 < m) (n := k + 1) (by omega), hc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005867.main) := by
  intro h
  obtain ⟨P, _, hsym, hp⟩ := h 0
  have hS : roughSeries 0 = (PowerSeries.invOneSubPow ℤ 2).val := by
    ext k
    rw [roughSeries, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
    simp [primePrefix, nth_pos, Nat.choose_one_right, Nat.add_comm]
  have hI : (1 - PowerSeries.X : PowerSeries ℤ) ^ 2 * (PowerSeries.invOneSubPow ℤ 2).val = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact (PowerSeries.invOneSubPow ℤ 2).inv_val
  simp only [period, Finset.range_zero, Finset.prod_empty, pow_one, ← pow_two, hS, hI] at hp
  have hc0 : P.coeff 0 = 1 := by
    simpa using (congrArg (PowerSeries.coeff 0) hp).symm
  have hc1 : P.coeff 1 = 0 := by
    simpa using (congrArg (PowerSeries.coeff 1) hp).symm
  have hs := hsym 0 (by simp [period])
  simp [period, hc0, hc1] at hs
