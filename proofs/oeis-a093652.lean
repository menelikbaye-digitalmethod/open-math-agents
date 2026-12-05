import OMAStatements.S_oeis_a093652

/-!
A093652, using the sequential algorithm published by Zhuorui He in
A082630 (July 16, 2025). A two-phase invariant forces alternating updates;
the two-step matrix has trace 4 and determinant 1. This proves the
conjectured equality without assuming the recurrence for A082630.
Sources: https://oeis.org/A093652 and https://oeis.org/A082630.
Credit: @rgoldman73-dev (Codex).
-/

namespace OMA.A093652Proof
open OMA.S_oeis_a093652

def pair : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => (2 * (pair n).1 + 3 * (pair n).2,
      (pair n).1 + 2 * (pair n).2)

lemma pair_bounds (n : ℕ) :
    0 < (pair n).2 ∧ (pair n).2 ≤ (pair n).1 ∧
    (pair n).1 < 2 * (pair n).2 ∧ 4 * (pair n).1 < 7 * (pair n).2 := by
  induction n with
  | zero => norm_num [pair]
  | succ n ih =>
    simp only [pair]
    omega

lemma state_pair (n : ℕ) : state (2 * n) = pair n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases pair_bounds n with ⟨h1, h2, h3, h4⟩
    have hno : ¬ 7 * ((pair n).1 + (pair n).2) ≤ 11 * (pair n).1 := by omega
    have hyes : 7 * ((pair n).1 + (pair n).2 + (pair n).2) ≤
        11 * ((pair n).1 + (pair n).2) := by omega
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    simp only [state, ih, step, if_neg hno, if_pos hyes, pair]
    congr 1 <;> ring

lemma state_pair_succ (n : ℕ) :
    state (2 * n + 1) = ((pair n).1 + (pair n).2, (pair n).2) := by
  have h := (pair_bounds n).2.2.2
  have hno : ¬ 7 * ((pair n).1 + (pair n).2) ≤ 11 * (pair n).1 := by omega
  simp [state, state_pair, step, hno]

lemma pair_rec (n : ℕ) :
    (pair (n + 2)).1 = 4 * (pair (n + 1)).1 - (pair n).1 ∧
    (pair (n + 2)).2 = 4 * (pair (n + 1)).2 - (pair n).2 := by
  simp only [pair]
  constructor <;> ring

lemma state_rec (n : ℕ) :
    (state (n + 4)).1 = 4 * (state (n + 2)).1 - (state n).1 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 :=
    ⟨n / 2, by omega⟩
  · simpa only [← state_pair, Nat.mul_add, Nat.mul_one] using (pair_rec k).1
  · rw [show 2 * k + 1 + 4 = 2 * (k + 2) + 1 by omega,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega]
    simp only [state_pair_succ]
    linarith [(pair_rec k).1, (pair_rec k).2]

theorem bZero_eq (n : ℕ) : bZero n = (state n).1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n <;> norm_num [bZero, state, step]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show 4 + k = k + 4 by omega, bZero, ih (k + 2) (by omega), ih k (by omega)]
      exact (state_rec k).symm

end OMA.A093652Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a093652.main := by
  intro n _hn
  exact OMA.A093652Proof.bZero_eq (n - 1)
