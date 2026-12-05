import OMAStatements.S_oeis_a284946
open OMA.S_oeis_a284946
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284946.main) := fun h => by
  have e := (h 2 (by norm_num)).2
  have u := Nat.nth_count (p := fun i => 1 ≤ i ∧ A284944 i = 1) (n := 3) (by decide +kernel)
  rw [show Nat.count (fun i => 1 ≤ i ∧ A284944 i = 1) 3 = 1 by decide +kernel] at u
  rw [show a 2 = 3 from u] at e
  push_cast at e
  nlinarith [Real.sq_sqrt (zero_le_two (α := ℝ)), Real.sqrt_nonneg 2]
