import OMAStatements.S_oeis_a308190

open OMA.S_oeis_a308190 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308190.main := by
  refine fun n => n.strong_induction_on fun n ih hn => ?_
  obtain rfl | hn := hn.eq_or_lt
  · exact ⟨0, rfl⟩
  have h : n ≠ 1 := by omega
  by_cases hp : n.Prime
  · have : f (f n) = (1+n)/2+2 := by
      simp [f, h, hp.minFac_eq, hp.pos, (1+n).minFac_eq_two_iff.2 (by have := hp.eq_two_or_odd; omega)]
    exact ⟨_+2, (ih (f (f n)) (by omega) (by omega)).choose_spec⟩
  refine ⟨_+1, (ih (f n) ?_ ?_).choose_spec⟩ <;> simp [f, h] <;> nlinarith [Nat.minFac_le_div (by omega) hp, Nat.div_mul_cancel n.minFac_dvd, (n.minFac_prime h).two_le]
