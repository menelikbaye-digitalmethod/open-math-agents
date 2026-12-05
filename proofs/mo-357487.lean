import OMAStatements.S_mo_357487

/-!
Counterexample in dimension one: `f p x = p * x`, `g p x = |x| - 1`. The feasible set is
`[-1, 1]`; for `p > 0` the only minimiser is `-1` and for `p < 0` it is `1`. The sets of
parameters where a continuous selection equals `-1`, respectively `1`, are closed, so both
contain `0`: contradiction.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357487.main) := by
  intro h
  obtain ⟨xs, hxs, hmin⟩ := h 1 (fun p x => p * x 0) (fun _ x => |x 0| - 1)
    (by fun_prop) (by fun_prop)
    (fun p => ⟨convex_univ, fun x _ y _ a b _ _ _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact le_of_eq (by ring)⟩)
    (fun _ => ⟨convex_univ, fun x _ y _ a b ha hb hab => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := abs_add_le (a * x 0) (b * y 0)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
      nlinarith⟩)
    (fun p => by
      rcases le_or_gt 0 p with hp | hp
      · exact ⟨fun _ => -1, by norm_num, fun y hy => by
          nlinarith [(abs_le.mp (by linarith : |y 0| ≤ 1)).1]⟩
      · exact ⟨fun _ => 1, by norm_num, fun y hy => by
          nlinarith [(abs_le.mp (by linarith : |y 0| ≤ 1)).2]⟩)
  have hc : Continuous fun p : ℝ => xs p 0 := (continuous_apply 0).comp hxs
  have e1 : xs 0 0 = -1 :=
    closure_minimal (s := Set.Ioi (0 : ℝ)) (fun p hp => by
      have h6 : p * xs p 0 ≤ p * (-1) := (hmin p).2 (fun _ => -1) (by norm_num)
      have h5 := (abs_le.mp (by linarith [(hmin p).1] : |xs p 0| ≤ 1)).1
      have hp' : (0 : ℝ) < p := hp
      show xs p 0 = -1
      nlinarith) (isClosed_eq hc continuous_const) (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
  have e2 : xs 0 0 = 1 :=
    closure_minimal (s := Set.Iio (0 : ℝ)) (fun p hp => by
      have h6 : p * xs p 0 ≤ p * 1 := (hmin p).2 (fun _ => 1) (by norm_num)
      have h5 := (abs_le.mp (by linarith [(hmin p).1] : |xs p 0| ≤ 1)).2
      have hp' : p < (0 : ℝ) := hp
      show xs p 0 = 1
      nlinarith) (isClosed_eq hc continuous_const) (by rw [closure_Iio]; exact Set.mem_Iic.mpr le_rfl)
  linarith
