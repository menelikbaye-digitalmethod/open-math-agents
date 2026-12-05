import OMAStatements.S_oeis_a380038

open scoped BigOperators
open OMA.S_oeis_a380038

private theorem zeros (n k : ℕ) (hn : 0 < n ∨ 0 < k) :
    entry (fun _ => 0) n k = 0 := by
  rw [entry]
  split
  · rename_i hk
    simp [show n ≠ 0 by omega]
  · rename_i hk
    split
    · rfl
    · rw [zeros (n - k) k (by omega), zeros (n - k + 1) (k - 1) (by omega)]
      rfl
termination_by n + k
decreasing_by all_goals omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380038.main) := by
  classical
  rintro ⟨N, hN⟩
  let t := N * (6 * N + 1)
  have hN' : N ≤ t + 1 := by
    dsimp [t]
    nlinarith
  have hzero : rowNorm (fun _ => 0) (t + 1) = 0 := by
    unfold rowNorm
    simp [zeros _ _ (Or.inl (Nat.succ_pos t))]
  have hm : ∃ m : ℤ, m * (3 * m + 1) / 2 = (t : ℤ) := by
    refine ⟨2 * (N : ℤ), ?_⟩
    have he : (2 * (N : ℤ)) * (3 * (2 * (N : ℤ)) + 1) = 2 * (t : ℤ) := by
      unfold t
      push_cast
      ring
    rw [he]
    omega
  have hne : pentagonalCoefficient t ≠ 0 := by
    unfold pentagonalCoefficient
    rw [dif_pos hm]
    exact pow_ne_zero _ (by decide)
  have hentry : entry pentagonalCoefficient (t + 1) 0 = pentagonalCoefficient t := by
    rw [entry]
    simp
  have hpos : 0 < (entry pentagonalCoefficient (t + 1) 0).natAbs := by
    rw [hentry]
    exact Nat.pos_of_ne_zero (by simpa using hne)
  have hle : (entry pentagonalCoefficient (t + 1) 0).natAbs ≤
      rowNorm pentagonalCoefficient (t + 1) :=
    Finset.single_le_sum (f := fun k => (entry pentagonalCoefficient (t + 1) k).natAbs)
      (fun _ _ => Nat.zero_le _) (by simp)
  have hb := hN (t + 1) hN' (fun _ => 0)
  omega
