import OMAStatements.S_oeis_a203150
import Mathlib

/-! Two steps of the recurrence give the closed form at even indices,
`products (2k) = (2^k, 3k 2^k / 2)`; one more step gives odd indices. -/

namespace OMA.P203150

open OMA.S_oeis_a203150

lemma st (n : ℕ) : products (n + 1) =
    ((products n).1 * digit n, (products n).2 * digit n + (products n).1) := rfl

lemma d0 (k : ℕ) : digit (2 * k) = 1 := by simp [digit]

lemma d1 (k : ℕ) : digit (2 * k + 1) = 2 := by simp [digit, Nat.add_mod]

lemma closed (k : ℕ) :
    (products (2 * k)).1 = 2 ^ k ∧ 2 * (products (2 * k)).2 = 3 * (k : ℤ) * 2 ^ k := by
  induction k with
  | zero => simp [products]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, st, st]
    simp only [d0, d1, ih.1]
    refine ⟨by ring, ?_⟩
    push_cast
    linear_combination 2 * ih.2

end OMA.P203150

open OMA.P203150 OMA.S_oeis_a203150 in
theorem OMA.solution : type_of% @OMA.S_oeis_a203150.main := by
  intro n hn
  dsimp only
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by rw [← sq, hr]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hbR : (2 : ℝ) * (a (2 * (j + 1)) : ℝ) = 3 * ((j : ℝ) + 1) * 2 ^ (j + 1) := by
      exact_mod_cast (closed (j + 1)).2
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
      show √2 ^ (2 * j + 1) = 2 ^ j * √2 by rw [pow_succ, pow_mul, hr], pow_mul]
    push_cast
    linear_combination (1 / 2 : ℝ) * hbR - (3 / 2 * ((j : ℝ) + 1) * 2 ^ j) * h2
  · have hb1R : (a (2 * k + 1) : ℝ) = 2 ^ k + ((products (2 * k)).2 : ℝ) := by
      rw [a, st, d0, (closed k).1]
      push_cast
      ring
    have hbR : (2 : ℝ) * ((products (2 * k)).2 : ℝ) = 3 * (k : ℝ) * 2 ^ k := by
      exact_mod_cast (closed k).2
    rw [Nat.add_sub_cancel, pow_mul, hr, pow_succ, pow_mul]
    push_cast
    linear_combination hb1R + (1 / 2 : ℝ) * hbR
