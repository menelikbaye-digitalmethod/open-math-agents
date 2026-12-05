import OMAStatements.S_oeis_a274232
import Mathlib

namespace OMA.S_oeis_a274232

def f (N : ℕ) : ℕ := ∑ c ∈ Finset.range (N / 3 + 1), ((N - c) / 2 + 1 - c)

lemma f_step (N : ℕ) : f (N + 6) = f N + N + 6 := by
  unfold f
  rw [show (N + 6) / 3 + 1 = N / 3 + 1 + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_congr rfl fun c hc => show (N + 6 - c) / 2 + 1 - c = (N - c) / 2 + 1 - c + 3 by
      simp at hc; omega, Finset.sum_add_distrib]
  simp
  omega

lemma f_closed (N : ℕ) (h : N % 6 = 2 ∨ N % 6 = 4) : 12 * f N = N ^ 2 + 6 * N + 8 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases lt_or_ge N 6 with hN | hN
    · interval_cases N <;> first | decide | omega
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
      rw [f_step]
      linarith [ih M (by omega) (by omega)]

lemma pow_mod6 (n : ℕ) (hn : 0 < n) : 2 ^ n % 6 = 2 ∨ 2 ^ n % 6 = 4 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · decide
    rcases ih (by omega) with h | h <;> omega

lemma closed (n : ℕ) (hn : 0 < n) : 12 * a n = 8 + 3 * 2 ^ (n + 1) + 4 ^ n := by
  rw [show a n = f (2 ^ n) by simp [a, f], f_closed _ (pow_mod6 n hn), ← pow_right_comm]
  ring

end OMA.S_oeis_a274232

open OMA.S_oeis_a274232 in
theorem OMA.solution : type_of% @OMA.S_oeis_a274232.main := by
  refine ⟨closed, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have := closed (m + 1) (by omega)
  have := closed (m + 2) (by omega)
  have := closed (m + 3) (by omega)
  have := closed (m + 4) (by omega)
  simp only [Nat.reduceSubDiff, pow_succ] at *
  omega
