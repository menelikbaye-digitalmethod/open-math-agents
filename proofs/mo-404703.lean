import OMAStatements.S_mo_404703

theorem OMA.solution : type_of% @OMA.S_mo_404703.main := by
  intro p
  constructor
  · intro h
    by_contra hp
    rcases lt_or_gt_of_ne hp with hp | hp
    · have hd : p ^ 2 + 1 ∣ -p := dvd_neg.mpr h
      have hl := Int.le_of_dvd (by omega : 0 < -p) hd
      nlinarith [sq_nonneg (p + 1)]
    · have hl := Int.le_of_dvd hp h
      nlinarith [sq_nonneg (p - 1)]
  · rintro rfl
    simp