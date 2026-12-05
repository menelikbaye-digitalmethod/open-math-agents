import OMAStatements.S_oeis_a131401
theorem OMA.solution : type_of% @OMA.S_oeis_a131401.main := by
  intro n (hn : 0 < n)
  simp [OMA.S_oeis_a131401.a, Nat.sInf_eq_zero, Set.eq_empty_iff_forall_notMem, hn.ne']
  refine ⟨fun h => ?_, by rintro rfl x h; exact ⟨1, by simp_all⟩⟩
  obtain ⟨m, k, h, l⟩ := h _ dvd_rfl
  by_contra
  linarith [Nat.le_of_dvd (Nat.fib_pos.2 k) l, Nat.fib_mono (le_max_left m 2), (Nat.fib_lt_fib (le_max_right m 2)).2 (max_lt h (by omega))]
