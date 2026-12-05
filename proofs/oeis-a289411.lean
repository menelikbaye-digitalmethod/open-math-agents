import OMAStatements.S_oeis_a289411

open OMA.S_oeis_a289411

namespace RooDig

/-- Appending a decimal digit `d` adds `d` to the digit sum. -/
private theorem ds_step (q d : ℕ) (hd : d < 10) : A007953 (10 * q + d) = A007953 q + d := by
  unfold A007953
  rcases Nat.eq_zero_or_pos (10 * q + d) with h | h
  · have hq : q = 0 := by omega
    have hd0 : d = 0 := by omega
    subst hq
    subst hd0
    simp
  · rw [Nat.digits_def' (b := 10) (by norm_num) h]
    have h1 : (10 * q + d) % 10 = d := by omega
    have h2 : (10 * q + d) / 10 = q := by omega
    rw [h1, h2, List.sum_cons]
    omega

/-- A multiple of 5 ends in 0 or 5, so adding `e ≤ 4` to it causes no carry. -/
private theorem ds5_add (q e : ℕ) (he : e ≤ 4) : A007953 (5 * q + e) = A007953 (5 * q) + e := by
  have h1 : 5 * q = 10 * (5 * q / 10) + (5 * q) % 10 := by omega
  have h2 : 5 * q + e = 10 * (5 * q / 10) + ((5 * q) % 10 + e) := by omega
  have e1 : A007953 (10 * (5 * q / 10) + ((5 * q) % 10 + e))
      = A007953 (5 * q / 10) + ((5 * q) % 10 + e) := ds_step _ _ (by omega)
  have e2 : A007953 (10 * (5 * q / 10) + (5 * q) % 10)
      = A007953 (5 * q / 10) + (5 * q) % 10 := ds_step _ _ (by omega)
  have e3 := (congrArg A007953 h1).trans e2
  have e4 := (congrArg A007953 h2).trans e1
  rw [e4, e3]
  omega

/-- The summand of the sequence before taking the sign. -/
private def g (n : ℕ) : ℤ := (A007953 (5 * n) : ℤ) - (A007953 n : ℤ)

/-- Appending a decimal digit `d` changes `g` by an amount that depends on `d` only. -/
private theorem g_step (q d : ℕ) (hd : d < 10) :
    g (10 * q + d) = g q + ((d / 2 : ℕ) : ℤ) + 5 * ((d % 2 : ℕ) : ℤ) - (d : ℤ) := by
  unfold g
  have h1 : 5 * (10 * q + d) = 10 * (5 * q + d / 2) + 5 * (d % 2) := by omega
  have e1 : A007953 (10 * (5 * q + d / 2) + 5 * (d % 2))
      = A007953 (5 * q + d / 2) + 5 * (d % 2) := ds_step _ _ (by omega)
  have e2 : A007953 (5 * q + d / 2) = A007953 (5 * q) + d / 2 := ds5_add _ _ (by omega)
  have e3 : A007953 (10 * q + d) = A007953 q + d := ds_step _ _ hd
  rw [h1, e1, e2, e3]
  omega

/-- Replacing every one of the `k` decimal digits `d` of `j` by `9 - d` negates `g`. -/
private theorem g_compl : ∀ k j : ℕ, j < 10 ^ k → g (10 ^ k - 1 - j) = - g j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp [g, A007953]
  | succ k ih =>
    intro j hj
    have hP : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
    rw [hP] at hj ⊢
    have hq : j / 10 < 10 ^ k := by omega
    have h1 : 10 * 10 ^ k - 1 - j = 10 * (10 ^ k - 1 - j / 10) + (9 - j % 10) := by omega
    have h2 : j = 10 * (j / 10) + j % 10 := by omega
    have s1 := g_step (10 ^ k - 1 - j / 10) (9 - j % 10) (by omega)
    have s2 := g_step (j / 10) (j % 10) (by omega)
    rw [← h1] at s1
    rw [← h2] at s2
    have s3 := ih (j / 10) hq
    omega

private theorem a_succ (n : ℕ) : a (n + 1) = a n + Int.sign (g (n + 1)) := by
  unfold a g
  exact Finset.sum_range_succ _ _

end RooDig

theorem OMA.solution : type_of% @OMA.S_oeis_a289411.main := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hP : (10 : ℕ) ^ (m + 1) = 2 * (5 * 10 ^ m) := by ring
  have hpos : 0 < 5 * 10 ^ m := by positivity
  have hM : 10 ^ (m + 1) / 2 - 1 = 5 * 10 ^ m - 1 := by omega
  rw [hM]
  intro i
  induction i with
  | zero =>
    intro _
    simp
  | succ i ih =>
    intro hi
    have h0 := ih (by omega)
    have e1 : 5 * 10 ^ m - 1 - i = (5 * 10 ^ m - 1 - (i + 1)) + 1 := by omega
    have s1 := RooDig.a_succ (5 * 10 ^ m - 1 - (i + 1))
    rw [← e1] at s1
    have s2 := RooDig.a_succ (5 * 10 ^ m - 1 + i)
    have hc := RooDig.g_compl (m + 1) (5 * 10 ^ m - 1 + i + 1) (by omega)
    have e2 : 10 ^ (m + 1) - 1 - (5 * 10 ^ m - 1 + i + 1) = 5 * 10 ^ m - 1 - i := by omega
    rw [e2] at hc
    rw [hc, Int.sign_neg] at s1
    have e3 : 5 * 10 ^ m - 1 + (i + 1) = 5 * 10 ^ m - 1 + i + 1 := by omega
    rw [e3, s2]
    linarith
