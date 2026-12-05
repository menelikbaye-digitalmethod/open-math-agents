import OMAStatements.S_oeis_a350126

open OMA.S_oeis_a350126

theorem OMA.solution : type_of% @OMA.S_oeis_a350126.main := by
  intro K hK n hn
  have SS : ∀ k, S K (k + 1) = S K k + K k := fun k => Finset.sum_range_succ _ _
  have M : StrictMono (S K) := strictMono_nat_of_lt_succ fun k => by rw [SS]; rcases hK.1 k with h | h <;> omega
  have S0 : S K 0 = 0 := by simp [S]
  have U : ∀ n r, 1 ≤ r → S K (r - 1) < n → n ≤ S K r → b K n = r := fun n r hr h1 h2 =>
    le_antisymm (Nat.sInf_le h2) (le_csInf ⟨r, h2⟩ fun k (hk : n ≤ S K k) => by
      by_contra h; have := M.monotone (show k ≤ r - 1 by omega); omega)
  have B : ∀ n, 1 ≤ n → 1 ≤ b K n ∧ S K (b K n - 1) < n ∧ n ≤ S K (b K n) := fun n hn => by
    have h : n ≤ S K (b K n) := Nat.sInf_mem (⟨n, M.id_le n⟩ : {k | n ≤ S K k}.Nonempty)
    have : b K n ≠ 0 := fun h0 => by rw [h0, S0] at h; omega
    refine ⟨by omega, not_le.1 fun h' => ?_, h⟩
    have : b K n ≤ b K n - 1 := Nat.sInf_le h'; omega
  obtain ⟨h1, h2, h3⟩ := B (n - 1) (by omega)
  generalize b K (n - 1) = m at h1 h2 h3 ⊢
  obtain ⟨q1, q2, q3⟩ := B m h1
  have e1 := SS (m - 1); have e2 := SS (b K m - 1); have e3 := SS m
  rw [Nat.sub_add_cancel h1] at e1; rw [Nat.sub_add_cancel q1] at e2
  have R := hK.2.2 (b K m - 1) (m - 1 - S K (b K m - 1)) (by omega)
  change K (S K _ + _) = _ at R
  rw [show S K (b K m - 1) + (m - 1 - S K (b K m - 1)) = m - 1 by omega] at R
  have := hK.1 m; have := hK.1 (m - 1)
  rcases (by omega : n - 1 = S K (m - 1) + 1 ∨ n - 1 = S K (m - 1) + 2) with h | h
  · have : 2 ≤ m := by_contra fun h' => by rw [show m - 1 = 0 by omega, S0] at h; omega
    have := M (show m - 2 < m - 1 by omega)
    rw [U (n - 2) (m - 1) (by omega) (by rw [show m - 1 - 1 = m - 2 by omega]; omega) (by omega)]
    rcases hK.1 (m - 1) with k | k
    · rw [U n (m + 1) (by omega) (by rw [Nat.add_sub_cancel]; omega) (by rw [SS]; omega)]; split_ifs at R <;> omega
    · rw [U n m h1 (by omega) (by omega)]; split_ifs at R <;> omega
  · rw [U (n - 2) m h1 (by omega) (by omega), U n (m + 1) (by omega) (by rw [Nat.add_sub_cancel]; omega) (by rw [SS]; omega)]
    split_ifs at R <;> omega
