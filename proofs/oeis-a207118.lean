import OMAStatements.S_oeis_a207118
import Mathlib

open OMA.S_oeis_a207118

namespace OMA.P_oeis_a207118

def Q (k : ℕ) : ℤ := (k : ℤ) ^ 3 + 6 * (k : ℤ) ^ 2 + 8 * k + 3

theorem ch (m : ℕ) : chains m 0 = 1 ∧ chains m 3 = m + 1 ∧ chains m 4 = m + 1 ∧
    2 * chains m 5 = (m + 1) * (m + 2) ∧ 2 * chains m 6 = (m + 1) * (m + 2) ∧
    3 * chains m 7 = Q m := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [chains, show options 0 = [0] by decide, show options 3 = [0, 3] by decide,
      show options 4 = [0, 4] by decide, show options 5 = [0, 4, 5] by decide,
      show options 6 = [0, 4, 6] by decide, show options 7 = [0, 3, 4, 5, 6, 7] by decide,
      List.map, List.sum_cons, List.sum_nil, Q] at *
    push_cast at *
    obtain ⟨_, _, _, _, _, _⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem A (m : ℕ) (h : 0 < m) : (arrays m : ℚ) = Q ((m + 1) / 2) * Q (m / 2) / 9 := by
  simp only [arrays, if_neg h.ne', ← (ch _).2.2.2.2.2]
  push_cast
  ring

end OMA.P_oeis_a207118

open OMA.P_oeis_a207118 in
theorem OMA.solution : type_of% @OMA.S_oeis_a207118.main := by
  refine ⟨fun k _ => ?_, fun k => ?_, fun n => ?_⟩
  rotate_right
  rcases Nat.lt_or_ge n 13 with h | h
  · interval_cases n <;> decide +kernel
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 13 ∨ n = 2 * k + 14 := ⟨(n - 13) / 2, by omega⟩
  all_goals
    simp (disch := omega) only [denTimesSeries, delayed, numerator, evenPoly, oddPoly, if_pos, if_neg]
    qify
    simp (disch := omega) only [A,
      show ∀ a b, b ≤ a → 2 * k + a - b = 2 * k + (a - b) by omega,
      show ∀ a, 2 * k + a + 1 = 2 * k + (a + 1) by omega,
      show ∀ a, (2 * k + a) / 2 = k + a / 2 by omega, show 2 * k / 2 = k by omega,
      Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, Q]
    push_cast
    ring
