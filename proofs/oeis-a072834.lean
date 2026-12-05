import OMAStatements.S_oeis_a072834

open OMA.S_oeis_a072834

lemma OMAaux.a_add_four (n : ℕ) : a (n + 4) = a n + 16 := rfl

lemma OMAaux.pa_le (k : ℕ) : pa k ≤ 4 := by
  unfold pa
  split_ifs <;> omega

lemma OMAaux.closed : ∀ n, a n = 4 * n + pa (n % 4) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | m + 4, ih =>
      have h := ih m (by omega)
      have hm : (m + 4) % 4 = m % 4 := by omega
      rw [OMAaux.a_add_four, h, hm]
      ring

lemma OMAaux.low (n : ℕ) (hn : 0 < n) : (4 : ℝ) ≤ (a n : ℝ) / n := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hpos]
  have h : 4 * n ≤ a n := by
    rw [OMAaux.closed n]
    omega
  exact_mod_cast h

lemma OMAaux.upp (n : ℕ) (hn : 0 < n) : (a n : ℝ) / n ≤ 4 + 4 / (n : ℝ) := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hpos]
  have e : (4 + 4 / (n : ℝ)) * n = 4 * n + 4 := by
    field_simp
  rw [e]
  have h : a n ≤ 4 * n + 4 := by
    have := OMAaux.pa_le (n % 4)
    rw [OMAaux.closed n]
    omega
  exact_mod_cast h

theorem OMA.solution : type_of% @OMA.S_oeis_a072834.main := by
  refine ⟨OMAaux.closed, ?_, OMAaux.low, OMAaux.a_add_four⟩
  have hlim : Filter.Tendsto (fun n : ℕ => (4 : ℝ) + 4 / (n : ℝ)) Filter.atTop (nhds 4) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).const_add (4 : ℝ)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn using OMAaux.low n hn
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn using OMAaux.upp n hn
