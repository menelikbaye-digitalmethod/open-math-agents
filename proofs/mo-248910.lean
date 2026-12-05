import OMAStatements.S_mo_248910

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_248910.main := by
  intro a b r s C δ hC hδ ha hr h
  let D := C + 1
  have hD : 0 < D := by dsimp [D]; linarith
  let u : ℝ := 1 / (2 * D)
  have hu : 0 < u := by dsimp [u]; positivity
  refine ⟨4 * D, min δ (u ^ 2), by positivity, lt_min hδ (by positivity), ?_⟩
  intro η hη hε
  have hηδ := hε.trans_le (min_le_left _ _)
  have hηu := hε.trans_le (min_le_right _ _)
  have hsq := Real.sq_sqrt hη.le
  have hpos := Real.sqrt_pos.2 hη
  have hsu : Real.sqrt η < u := by
    by_contra! hh
    nlinarith [sq_nonneg (Real.sqrt η - u), mul_nonneg hu.le (sub_nonneg.mpr hh)]
  have hhalf : D * η ≤ Real.sqrt η / 2 := by
    have huD : u * D = 1 / 2 := by dsimp [u]; field_simp
    nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hsu.le),
      mul_nonneg hpos.le (mul_nonneg hD.le (sub_nonneg.mpr hsu.le))]
  have hsmall : ∀ᶠ N in atTop, |r η N| < η := by
    have he := (hr η hη).eventually (Ioo_mem_nhds (a := -η) (b := η) (x := 0)
      (neg_lt_zero.mpr hη) hη)
    filter_upwards [he] with N hN
    exact abs_lt.mpr hN
  filter_upwards [h η hη hηδ, hsmall] with N hN hR
  have habs : |a η N| ≤ D * η := by
    rw [ha]
    calc
      |r η N + s η N| ≤ |r η N| + |s η N| := abs_add_le _ _
      _ ≤ D * η := by dsimp [D]; linarith [hN.2]
  have hb : Real.sqrt η / 4 ≤ b η N := by
    linarith [hN.1, le_abs_self (a η N)]
  have hbpos : 0 < b η N := by linarith
  refine ⟨hbpos, ?_⟩
  rw [abs_div, abs_of_pos hbpos, div_le_iff₀ hbpos]
  calc
    |a η N| ≤ D * η := habs
    _ = (4 * D * Real.sqrt η) * (Real.sqrt η / 4) := by
      calc
        D * η = D * (Real.sqrt η) ^ 2 := congrArg (D * ·) hsq.symm
        _ = _ := by ring
    _ ≤ (4 * D * Real.sqrt η) * b η N := by gcongr
