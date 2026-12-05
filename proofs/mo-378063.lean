import OMAStatements.S_mo_378063

open Filter OMA.S_mo_378063
open scoped Topology

private def cut (t : ℝ) : ℝ := min 1 (max 0 t)
private def bmp (t : ℝ) : ℝ := max 0 (1 - |t|)
private noncomputable def fn (p : ℝ × ℝ) : ℝ :=
  let t := p.2 - p.1 - 1
  (1 - cut t) * Real.cos (p.1 * p.2) + cut t * (Real.exp (-p.2) / (max 0 p.1 + 1)) + (max 0 p.1 + 2) * bmp t

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378063.main) := by
  intro h
  obtain ⟨C, hC⟩ := h fn (by unfold fn cut bmp; fun_prop (disch := intro; positivity))
    (fun _ ω _ _ => ⟨0, ⌈ω⌉₊, le_rfl, fun n hn x _ hxω => by
      have hs : x ≤ n := hxω.trans ((Nat.le_ceil ω).trans (by exact_mod_cast hn))
      have hc : cut (x - n - 1) = 0 := by simp [cut, max_eq_left (by linarith : x - n - 1 ≤ 0)]
      have hb : bmp (x - n - 1) = 0 := by rw [bmp, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      simp [fn, hc, hb]⟩)
    (fun n => tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop ((n : ℝ) + 2)] with x hx
      have hc : cut (x - n - 1) = 1 := by rw [cut, max_eq_right (by linarith), min_eq_left (by linarith)]
      have hb : bmp (x - n - 1) = 0 := by rw [bmp, abs_of_nonneg (by linarith), max_eq_left (by linarith)]
      simp [fn, hc, hb, max_eq_right (Nat.cast_nonneg n), div_self (by positivity : Real.exp (-x) / ((n : ℝ) + 1) ≠ 0)])
  let n := ⌈C⌉₊
  have hk := hC n ((n : ℝ) + 1) (by positivity)
  simp only [fn, add_sub_cancel_left, sub_self, cut, max_self, min_eq_right zero_le_one, sub_zero, one_mul, zero_mul,
    add_zero, bmp, abs_zero, max_eq_right zero_le_one, mul_one] at hk
  linarith [Nat.le_ceil C, le_abs_self (Real.cos ((n : ℝ) * ((n : ℝ) + 1)) + (max 0 (n : ℝ) + 2)),
    le_max_right 0 (n : ℝ), Real.neg_one_le_cos ((n : ℝ) * ((n : ℝ) + 1))]
