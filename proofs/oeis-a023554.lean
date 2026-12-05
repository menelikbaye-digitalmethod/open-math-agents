import OMAStatements.S_oeis_a023554

open OMA.S_oeis_a023554 Finset Nat in
-- a (n+2) = a (n+1) + a n + 2n + 7 via the Fibonacci recurrence termwise, then two-step induction.
theorem OMA.solution : type_of% @OMA.S_oeis_a023554.main := by
  have h n : a (n + 2) = a (n + 1) + a n + 2 * n + 7 := by
    simp [a, sum_range_succ, fib_add_two]
    rw [sum_congr rfl fun k (hk : k ∈ range n) => show ((k : ℤ) + 3) * fib (n + 2 - k + 1) =
      (k + 3) * fib (n + 1 - k + 1) + (k + 3) * fib (n - k + 1) by
        simp [Nat.sub_add_comm (mem_range.1 hk).le, fib_add_two]; ring, sum_add_distrib]
    ring
  exact twoStepInduction rfl rfl fun n _ _ => by simp [A022308, h] at *; omega
