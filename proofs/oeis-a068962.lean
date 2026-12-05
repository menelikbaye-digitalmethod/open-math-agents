import OMAStatements.S_oeis_a068962

-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a068962 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a068962.main := by
  have u m : S (m + 1) = S m + c m := sum_range_succ c m
  have v i : c (i + 6) = c i := by simp [c]
  have w i : 1 ≤ c i := (by decide : ∀ r < 6, 1 ≤ [1, 2, 3, 4, 3, 2].getD r 0) _ (i.mod_lt (by simp))
  have x m : S (m + 6) = S m + 15 := by
    induction m with
    | zero => decide
    | succ => grind
  have y j m : S (m + 6 * j) = S m + 15 * j := by
    induction j <;> grind
  have z : StrictMono S := strictMono_nat_of_lt_succ fun m => by linarith [u m, w m]
  have q n : ∃ m, S m = n * (n + 1) / 2 := by
    induction n using Nat.strong_induction_on with | _ n i =>
    rcases lt_or_ge n 15 with h | h
    · exact ((by decide +kernel : ∀ n < 15, ∃ m < 43, S m = n * (n + 1) / 2) n h).imp fun _ h => h.2
    · obtain ⟨k, rfl⟩ := Nat.le.dest h
      obtain ⟨m, h⟩ := i k (by omega)
      exact ⟨m + 6 * (k + 8), by rw [y, h]; grind⟩
  choose p q using q
  have s n : p (n + 15) = p n + 6 * (n + 8) := z.injective (by rw [y, q, q]; grind)
  have l n : p n ≤ p (n + 1) := z.le_iff_le.1 (by rw [q, q]; grind)
  have b n : a (n + 1) = p (n + 1) - p n := by
    rw [← Nat.card_Ioc, a]
    congr
    ext m
    grind [z.lt_iff_lt, z.le_iff_le, z.le_apply (x := p (n + 1)), q n, q (n + 1)]
  have t n : a (n + 16) = a (n + 1) + 6 := by grind
  have e (f : ℚ⟦X⟧) : f * (X ^ 16 - X ^ 15 - X + 1) = f * X ^ 16 - f * X ^ 15 - f * X ^ 1 + f := by
    ring
  refine (and_iff_left_of_imp fun R => ?_).2 fun n h => ?_
  · rw [e]
    trans X ^ 15 + X ^ 11 + X ^ 10 - X ^ 9 + X ^ 8 + X ^ 8 - X ^ 7 + X ^ 6 + X ^ 5 + X ^ 1
    · ext m
      simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
      rcases lt_or_ge m 17 with h | h
      · interval_cases m <;> norm_num [(by decide +kernel :
          ∀ n < 17, a n = [0, 1, 1, 1, 1, 2, 3, 2, 4, 3, 4, 5, 5, 5, 5, 6, 7].getD n 0)]
      · have := R m h
        qify at this
        simp (disch := omega) only [if_pos, if_neg]
        linarith
    · ring
  · obtain ⟨k, rfl⟩ := Nat.le.dest h
    grind
