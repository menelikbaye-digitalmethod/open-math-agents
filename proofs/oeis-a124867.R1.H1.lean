import OMAReductions.R_oeis_a124867_R1

-- Use 2 as the first prime for even n and 3 for odd n. Once q is chosen,
-- the sum determines the third prime. Testing divisors up to its square root
-- keeps the full finite check small enough for the kernel.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a124867_R1.H1 := by
  have cover : ∀ n ∈ List.range' 18 1000, ∃ q ∈ List.range 74,
      let p := 2 + n % 2
      let r := n - p - q
      p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ p + q + r = n := by
    simp_rw [Nat.prime_def_le_sqrt]
    decide +kernel
  intro n lo hi
  obtain ⟨q, _, cert⟩ := cover n (List.mem_range'_1.mpr (by omega))
  exact ⟨_, q, _, cert⟩
