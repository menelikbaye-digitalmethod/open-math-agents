import OMAStatements.S_oeis_a187044

-- r: rowSum (n+2) = rowSum (n+1) + (n+1) rowSum n + 1; the recurrence follows by rewriting with r.
open OMA.S_oeis_a187044 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a187044.main := by
  have r (n : ℕ) : rowSum (n+2) = rowSum (n+1) + (n+1) * rowSum n + 1 := by
    simp [rowSum, sum_range_succ _ (n+2), entry, sum_ite_of_true fun _ => mem_range_succ_iff.1, sum_add_distrib, mul_sum, sum_range_succ _ (n+1), add_right_comm]
    rcases n with _|_|n <;> simp [entry]
  rintro (_|_|_|m) h <;> simp_all
  ring
