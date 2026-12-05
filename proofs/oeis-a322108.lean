import OMAStatements.S_oeis_a322108
open OMA.S_oeis_a322108 in
theorem OMA.solution : type_of% @OMA.S_oeis_a322108.main := fun n h => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have c (m : ℕ) : 4 * cumulative m = m * (m + 2) + m % 2 := by
    induction m using Nat.twoStepInduction <;>
      simp [cumulative, Finset.sum_range_succ] at * <;> ring_nf at * <;> omega
  have S (n : ℕ) : 2 * steps n = n * (n + 1) := by
    have := (Nat.even_mul_succ_self n).two_dvd
    unfold steps; omega
  have hs := S (m + 1)
  have ht := S m
  simp only [distance, Nat.add_sub_cancel]
  generalize steps (m + 1) = s at *
  generalize steps m = t at *
  have A := c s
  have B := c (t + 1)
  have e1 : s = t + m + 1 := by ring_nf at hs ht ⊢; omega
  have e : correction (m + 1) = 2 + 2 * (s % 2 : ℕ) - 2 * ((t + 1) % 2 : ℕ) := by
    obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, m = 4 * k ∨ m = 4 * k + 1 ∨ m = 4 * k + 2 ∨ m = 4 * k + 3 :=
      ⟨m / 4, by omega⟩ <;> ring_nf at hs ht <;> simp [correction] <;> omega
  zify at *
  linear_combination 2 * A - 2 * B - e + (2 * s + 2 * (t + m + 1) + 4) * e1 + 2 * m * ht
