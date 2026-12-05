import OMAStatements.S_oeis_a143902

namespace S02A143902

open OMA.S_oeis_a143902 Finset

def S (k : ℕ) : ℕ := ∑ m ∈ Icc 1 k, R m (k + 1 - m)

theorem step (k : ℕ) : S (k + 2) = S k + ∑ m ∈ Icc 1 k, m + (k + 1) + (k + 2) / 2 := by
  have : ∀ m ∈ Icc 1 k, R m (k + 2 + 1 - m) = R m (k + 1 - m) + m := fun m hm => by
    simp at hm; simp only [R, show k + 2 + 1 - m = k + 1 - m + 2 by omega, mul_add]; omega
  rw [S, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_congr rfl this, sum_add_distrib, S]
  simp [R]
  omega

theorem T (k : ℕ) : 12 * S k + 3 * (k % 2) * (k + 1) = k * (k + 1) * (k + 2) := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih _ =>
    have g : ∀ k, 2 * ∑ m ∈ Icc 1 k, m = k * (k + 1) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [sum_Icc_succ_top (by omega)]; linarith
    have := g k
    have : 2 * ((k + 2) / 2) + k % 2 = k + 2 := by omega
    rw [step, show (k + 2) % 2 = k % 2 by omega]
    nlinarith

end S02A143902

open OMA.S_oeis_a143902 S02A143902 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143902.main := by
  intro k _
  have := T k
  unfold S at this
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩ <;> symm <;> unfold A006584
  · rw [if_neg (by omega), show (2 * j + 1) ^ 2 - 1 = 2 * j * (2 * j + 2) by ring_nf; omega]
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [show 2 * j % 2 = 0 by omega] at this
    linarith
  · rw [if_pos (by omega), show (2 * j + 1 + 1) ^ 2 - 4 = 2 * j * (2 * j + 4) by ring_nf; omega]
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [show (2 * j + 1) % 2 = 1 by omega] at this
    linarith
