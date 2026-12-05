import OMAStatements.S_mo_290928

open Set

theorem OMA.solution : type_of% @OMA.S_mo_290928.main := by
  intro x hx t₀ t ht α _ hα
  have hs : Continuous (dslope x t) := by
    apply continuous_iff_continuousAt.mpr
    intro τ
    rcases eq_or_ne τ t with rfl | h
    · exact continuousAt_dslope_same.mpr (hx _)
    · exact (continuousAt_dslope_of_ne h).mpr (hx.continuous.continuousAt)
  have hc : Continuous (fun τ : ℝ => dslope x t τ ^ 2 * (t - τ) ^ (1 - α)) :=
    (hs.pow 2).mul ((continuous_const.sub continuous_id).rpow_const fun _ =>
      Or.inr (sub_nonneg.mpr hα.le))
  apply (hc.intervalIntegrable t₀ t).congr_uIoo
  intro τ hτ
  rw [uIoo_of_le ht] at hτ
  have hpos : 0 < t - τ := sub_pos.mpr hτ.2
  have hdiff : x t - x τ = (t - τ) * dslope x t τ := by
    have he := sub_smul_dslope x t τ
    rw [smul_eq_mul] at he
    linear_combination he
  change dslope x t τ ^ 2 * (t - τ) ^ (1 - α) =
    (x t - x τ) ^ 2 / (t - τ) ^ (α + 1)
  rw [hdiff, show (1 - α) = 2 - (α + 1) by ring, Real.rpow_sub hpos, Real.rpow_two]
  ring
