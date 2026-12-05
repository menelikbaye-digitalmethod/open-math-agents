import OMAStatements.S_mo_460115

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_460115.main := by
  refine ⟨fun b c x₀ hb hc hc0 => ⟨fun h => ?_, fun ⟨y, hy, hy0, hev⟩ => ?_⟩, ?_⟩
  · refine ⟨fun x => b x + Real.sqrt (c x), hb.add (Real.continuous_sqrt.continuousAt.comp hc),
      by simp [hc0], ?_⟩
    filter_upwards [h] with x hx
    rw [add_sub_cancel_left, Real.sq_sqrt hx, sub_self]
  · filter_upwards [hev] with x hx
    have : c x = (y x - b x) ^ 2 := by linarith
    rw [this]; exact sq_nonneg _
  · refine ⟨Real.sin, fun x => -Real.sin x, Real.contDiff_sin, Real.contDiff_sin.neg,
      Real.sin_zero, by simp, fun x => ⟨by ring, by ring⟩, ?_⟩
    have hmem : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with x hx0 hx
    intro h
    have hs : Real.sin x = 0 := by linarith
    rcases lt_or_gt_of_ne (show x ≠ 0 from hx0) with hneg | hpos
    · have := Real.sin_neg_of_neg_of_neg_pi_lt hneg hx.1; linarith
    · have := Real.sin_pos_of_pos_of_lt_pi hpos hx.2; linarith
