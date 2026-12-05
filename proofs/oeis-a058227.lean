import OMAStatements.S_oeis_a058227

/-! Proof: induction on `n` for the closed form; the recurrence is `Finset.sum_Icc_succ_top`. -/

namespace OMA.S_oeis_a058227

open Finset

theorem a_succ (n : ℕ) : a (n + 1) = a n + 4 * (n + 1) * (2 ^ (n + 1) - 1) := by
  unfold a
  rw [sum_Icc_succ_top (by omega)]
  ring

theorem solution_main : (∀ n : ℕ, (a n : ℤ) = (8 * n - 8) * 2 ^ n - 2 * n ^ 2 - 2 * n + 8) ∧
    a 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n → a n = a (n - 1) + 4 * n * (2 ^ n - 1) := by
  refine ⟨?_, by simp [a], ?_⟩
  · intro n
    induction n with
    | zero => simp [a]
    | succ n ih =>
      rw [a_succ]
      have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      push_cast [h1]
      rw [ih]
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using a_succ m
end OMA.S_oeis_a058227

theorem OMA.solution : type_of% @OMA.S_oeis_a058227.main := OMA.S_oeis_a058227.solution_main
