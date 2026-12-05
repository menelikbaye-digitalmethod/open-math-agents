import OMAStatements.S_oeis_a294139

open OMA.S_oeis_a294139 in
theorem OMA.solution : type_of% @OMA.S_oeis_a294139.main := by
  have s n m (_ : m ≤ n) : (∑ i ∈ .Icc 1 m, (2 * i ^ 2 + 2 * (n - i) ^ 2 + i * (n - i)) : ℕ) =
      (m * (m + 1) * (2 * m + 1 - 3 * n) / 2 + 2 * n ^ 2 * m : ℚ) := by
    induction m <;> simp_all [Finset.sum_Icc_succ_top, le_of_lt]
    ring
  refine ⟨fun n h ⟨j, e⟩ => e ▸ ?_, fun n ⟨j, e⟩ => e ▸ ?_, fun n hn => (show n-8+8 = n by omega) ▸ ?_⟩
  all_goals
    qify
    simp (disch := omega) only [a, s, Nat.reduceSubDiff, push_cast,
      show ∀ x, (x+2)/2 = x/2+1 ∧ (x+x-1)/2 = x-1 ∧ 2*x/2 = x by omega]
    ring
