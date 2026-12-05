import OMAReductions.R_oeis_a185023_R1_H2_R1

/-! In every class exactly three of the first four iterates are non-multiples of `3`. -/

set_option maxHeartbeats 0 in
open OMA.S_oeis_a185023 in
theorem OMA.solution : OMA.R_oeis_a185023_R1_H2_R1.H3 := by
  intro n hn _ _ _ h
  have F v : v % 3 = 0 ∧ 3 * f v = v ∨ v % 3 = 1 ∧ 3 * f v + 1 = 4 * v ∨ v % 3 = 2 ∧ 3 * f v = 4 * v + 1 := by
    unfold f; split_ifs <;> omega
  have e : (∑ i ∈ Finset.range 4, if f^[i] n % 3 = 0 then 0 else 1) = 3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    change 0 + (if n % 3 = 0 then 0 else 1) + (if f n % 3 = 0 then 0 else 1) +
      (if f (f n) % 3 = 0 then 0 else 1) + (if f (f (f n)) % 3 = 0 then 0 else 1) = 3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    have a := F n
    have b := F (f n)
    have c := F (f (f n))
    split_ifs <;> omega
  refine ⟨4, by norm_num, ?_⟩
  dsimp only
  rw [e]
  nlinarith [pow_le_pow_left₀ (by omega) (show 25 * (4 * n + 1) ≤ 108 * n by omega) 3, pow_pos (show 0 < n by omega) 3]
