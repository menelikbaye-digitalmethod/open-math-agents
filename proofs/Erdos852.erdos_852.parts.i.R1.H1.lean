import OMAReductions.R_Erdos852_erdos_852_parts_i_R1

open Filter Real

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_i_R1.H1 := by
  rintro ⟨k, N, u, f⟩
  have v : (0 : ℝ) < k := Nat.cast_pos.2 u
  refine ⟨_, inv_pos.2 v, eventually_atTop.2 ⟨(N : ℝ) ⊔ 1, fun x w ↦ ?_⟩⟩
  rw [sup_le_iff] at w
  obtain ⟨n, H, m, l, d⟩ := f ⌊x⌋₊ (Nat.le_floor w.1)
  refine ⟨n, Nat.lt_of_lt_floor m, H, ?_, ?_⟩
  · rw [rpow_inv_lt_iff_of_pos (log_nonneg w.2) H.cast_nonneg v, rpow_natCast,
      log_lt_iff_lt_exp (zero_lt_one.trans_le w.2), ← Nat.cast_pow, ← exp_one_pow]
    refine (Nat.lt_of_floor_lt (Nat.lt_pow_of_log_lt one_lt_two l)).trans_le ?_
    push_cast; gcongr; exact exp_one_gt_two.le
  · rintro a ⟨p, q⟩ b ⟨r, s⟩ e
    obtain ⟨i, rfl⟩ := Nat.le.dest p
    obtain ⟨j, rfl⟩ := Nat.le.dest r
    rcases lt_trichotomy i j with h | rfl | h
    · cases d i j h (by omega) e
    · rfl
    · cases d j i h (by omega) e.symm
