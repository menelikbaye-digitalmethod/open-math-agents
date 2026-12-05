import OMAStatements.S_mo_428296

open Real Set MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_428296.main := by
  intro a ha hae
  let g (x : ℝ) := a * exp (-x) - x
  have gc : Continuous g := by unfold g; fun_prop
  have gd : StrictAnti g := by
    intro x y hxy
    have hh : exp (-y) < exp (-x) := exp_lt_exp.mpr (neg_lt_neg hxy)
    dsimp [g]
    nlinarith [mul_lt_mul_of_pos_left hh ha]
  have g0 : 0 < g 0 := by simpa [g] using ha
  have g1 : g 1 < 0 := by
    have h := (div_lt_one (exp_pos 1)).mpr hae
    simpa [g, exp_neg, div_eq_mul_inv, sub_lt_zero] using h
  obtain ⟨w, hw, hz⟩ := intermediate_value_Ioo' (zero_le_one : (0:ℝ) ≤ 1)
    gc.continuousOn (show (0:ℝ) ∈ Ioo (g 1) (g 0) from ⟨g1,g0⟩)
  have fixpoint (x : ℝ) : g x = 0 ↔ x * exp x = a := by
    dsimp [g]
    rw [sub_eq_zero, exp_neg, ← div_eq_mul_inv, div_eq_iff (exp_ne_zero x)]
    exact eq_comm
  refine ⟨w, hw, (fixpoint w).mp hz, fun z h => gd.injective (((fixpoint z).mpr h).trans hz.symm), ?_⟩
  have ci : Continuous (fun x => max (g x) 0) := gc.max continuous_const
  have hleft : (∫ x in (0:ℝ)..w, max (g x) 0) = ∫ x in (0:ℝ)..w, g x := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le hw.1.le] at hx
    exact max_eq_left (hz ▸ gd.antitone hx.2)
  have hright : (∫ x in w..1, max (g x) 0) = 0 := by
    calc
      _ = ∫ _x in w..1, (0:ℝ) := by
        apply integral_congr
        intro x hx
        rw [uIcc_of_le hw.2.le] at hx
        exact max_eq_right (hz ▸ gd.antitone hx.1)
      _ = 0 := by simp
  let F (x : ℝ) := -a * exp (-x) - x^2/2
  have hd (x : ℝ) : HasDerivAt F (g x) x := by
    dsimp [F,g]
    convert! (((hasDerivAt_id x).neg.exp.const_mul (-a)).sub
      (((hasDerivAt_id x).pow 2).div_const 2)) using 1 <;> simp <;> ring
  change (∫ x in (0:ℝ)..1, max (g x) 0) = _
  rw [← integral_add_adjacent_intervals (ci.intervalIntegrable ..) (ci.intervalIntegrable ..),
      hleft, hright, add_zero, integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (gc.intervalIntegrable ..)]
  change a * exp (-w) - w = 0 at hz
  simp [F]
  nlinarith
