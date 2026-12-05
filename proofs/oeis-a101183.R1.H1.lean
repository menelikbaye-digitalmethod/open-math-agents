import OMAReductions.R_oeis_a101183_R1

-- Step oeis-a101183.R1.H1: for a single digit n, f(n) = n + n = 2n is already a multiple of n (k = 1).

theorem OMA.solution : OMA.R_oeis_a101183_R1.H1 := by
  intro n hn h10
  refine ⟨1, Nat.one_pos, ?_⟩
  show n ∣ OMA.S_oeis_a101183.f n
  unfold OMA.S_oeis_a101183.f
  rw [Nat.digits_of_lt 10 n (by omega) h10, List.sum_singleton]
  exact Dvd.intro 2 (by ring)
