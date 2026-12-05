import OMAReductions.R_Erdos295_erdos_295_R1

/-! Uniform harmonic envelope for the divisor reduction of problem 295.
The telescoping proof and logarithmic bound below are by Rolandjg, following
the ErdosStrausLower argument of mrmario2202. -/
-- uses note #575385

private lemma shifted_harmonic_le_log {N m : ℕ} (hN : 2 ≤ N) :
    (∑ i : Fin m, (1 / ((N + i.val : ℕ) : ℝ))) ≤
      Real.log ((((N : ℝ) - 1) + m) / ((N : ℝ) - 1)) := by
  let a : ℝ := (N : ℝ) - 1
  have ha : 0 < a := by dsimp [a]; exact sub_pos.mpr (by exact_mod_cast (show 1 < N by omega))
  let f (j : ℕ) := Real.log (a + j)
  have hterm (i : Fin m) : 1 / ((N + i.val : ℕ) : ℝ) ≤ f (i.val + 1) - f i.val := by
    have hx : 0 < a + i.val := by positivity
    have hp : 0 < a + i.val + 1 := by linarith
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hp hx)
    rw [Real.log_div hp.ne' hx.ne', inv_div] at h
    have hid : 1 / (a + i.val + 1) = 1 - (a + i.val) / (a + i.val + 1) := by field_simp; ring
    simpa [f, a, Nat.cast_add, add_assoc] using (hid.trans_le h)
  calc
    _ ≤ ∑ i : Fin m, (f (i.val + 1) - f i.val) := Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ i ∈ Finset.range m, (f (i + 1) - f i) :=
      Fin.sum_univ_eq_sum_range (fun j => f (j + 1) - f j) m
    _ = f m - f 0 := Finset.sum_range_sub f m
    _ = _ := by
      simp only [f, Nat.cast_zero, add_zero]
      rw [← Real.log_div (by positivity : (a + m) ≠ 0) ha.ne']

private lemma deficit_of_bounded_excess {N m : ℕ} (hN : 2 ≤ N) (C : ℝ)
    (hm : (m : ℝ) ≤ (Real.exp 1 - 1) * N + C) :
    (∑ i : Fin m, (1 / ((N + i.val : ℕ) : ℝ))) - 1 ≤
      (C + Real.exp 1 - 1) / (Real.exp 1 * ((N : ℝ) - 1)) := by
  let a : ℝ := (N : ℝ) - 1
  have ha : 0 < a := by dsimp [a]; exact sub_pos.mpr (by exact_mod_cast (show 1 < N by omega))
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have ht : 0 < (a + m) / a := by positivity
  have hh := shifted_harmonic_le_log (m := m) hN
  have hlog := Real.log_le_sub_one_of_pos (div_pos ht he)
  rw [Real.log_div ht.ne' he.ne', Real.log_exp] at hlog
  have hid : (a + m) / a / Real.exp 1 - 1 =
      ((a + m) - Real.exp 1 * a) / (Real.exp 1 * a) := by field_simp
  calc
    _ ≤ Real.log ((a + m) / a) - 1 := by simpa [a] using sub_le_sub_right hh 1
    _ ≤ (a + m) / a / Real.exp 1 - 1 := hlog
    _ = ((a + m) - Real.exp 1 * a) / (Real.exp 1 * a) := hid
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ Real.exp 1 * a)
      dsimp [a]
      nlinarith

theorem OMA.solution : OMA.R_Erdos295_erdos_295_R1.H1 := by
  intro C
  obtain ⟨A,hA⟩ := exists_nat_ge (2 * max (C + Real.exp 1 - 1) 0)
  refine ⟨A, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
  intro m hm
  let D := (∑ i : Fin m, 1 / ((N+i.val : ℕ) : ℝ)) - 1
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hepos : 0 < Real.exp 1 := Real.exp_pos _
  have den : 0 < Real.exp 1 * ((N : ℝ)-1) := mul_pos hepos (by linarith)
  have hb : D * (Real.exp 1 * ((N : ℝ)-1)) ≤ C + Real.exp 1 - 1 :=
    (le_div_iff₀ den).mp (deficit_of_bounded_excess hN C hm)
  change (N : ℝ)*D ≤ A
  by_cases hd : D ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd).trans (by positivity)
  have hscale : (N : ℝ) ≤ 2*(Real.exp 1 * ((N : ℝ)-1)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ (N : ℝ)-1 by linarith)]
  calc
    (N : ℝ)*D ≤ (2*(Real.exp 1*((N : ℝ)-1)))*D := mul_le_mul_of_nonneg_right hscale (by linarith)
    _ ≤ 2 * max (C + Real.exp 1 - 1) 0 := by
      have := le_max_left (C+Real.exp 1-1) (0 : ℝ)
      linarith
    _ ≤ A := hA
