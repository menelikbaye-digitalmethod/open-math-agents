import OMAStatements.S_mo_125941

open OMA.S_mo_125941 Filter

theorem OMA.solution : type_of% @OMA.S_mo_125941.main := by
  let e : Fin 6 → ℝ := ![42, 40, 38, 32, 22, 0]
  let q : ℝ := 41 / 42
  have he (s : Fin 6) : 0 ≤ e s ∧ e s ≤ 42 := by
    fin_cases s <;> norm_num [e, Matrix.cons_val_succ]
  have hstep (s : Fin 6) (h : s ≠ 5) :
      e s = 1 + (e (afterHead s) + e (afterTail s)) / 2 := by
    fin_cases s
    · change (42 : ℝ) = 1 + (40 + 42) / 2
      norm_num
    · change (40 : ℝ) = 1 + (40 + 38) / 2
      norm_num
    · change (38 : ℝ) = 1 + (32 + 42) / 2
      norm_num
    · change (32 : ℝ) = 1 + (40 + 22) / 2
      norm_num
    · change (22 : ℝ) = 1 + (0 + 42) / 2
      norm_num
    · exact (h rfl).elim
  have hq : 0 ≤ q := by norm_num [q]
  have bound (n : ℕ) (s : Fin 6) :
      0 ≤ e s - capped n s ∧ e s - capped n s ≤ q ^ n * e s := by
    induction n generalizing s with
    | zero => simpa [capped] using (he s).1
    | succ n ih =>
      by_cases hs : s = 5
      · subst s
        simp only [capped, if_pos rfl]
        change 0 ≤ (0 : ℝ) - 0 ∧ 0 - 0 ≤ q ^ (n + 1) * 0
        simp
      · rw [capped, if_neg hs, pow_succ]
        obtain ⟨ha, ha'⟩ := ih (afterHead s)
        obtain ⟨hb, hb'⟩ := ih (afterTail s)
        have hsum := hstep s hs
        have hav : (e (afterHead s) + e (afterTail s)) / 2 ≤ q * e s := by
          dsimp [q]
          linarith [(he s).2]
        have hmul := mul_le_mul_of_nonneg_left hav (pow_nonneg hq n)
        constructor
        · linarith
        · nlinarith only [ha', hb', hsum, hmul]
  have ht : Tendsto (fun n : ℕ => q ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq (by norm_num [q])
  have h0 : Tendsto (fun n => e 0 - capped n 0) atTop (nhds 0) := by
    apply squeeze_zero (fun n => (bound n 0).1) (fun n => (bound n 0).2)
    simpa using ht.mul_const (e 0)
  have h := (tendsto_const_nhds (x := e 0)).sub h0
  simpa [e] using h
