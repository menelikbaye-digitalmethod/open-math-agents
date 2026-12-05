import OMAStatements.S_oeis_a018918
import Mathlib.Tactic.IntervalCases

open OMA.S_oeis_a018918 PowerSeries

def c : ℕ → ℤ
  | 0 => 4
  | 1 => 7
  | 2 => 12
  | n + 3 => 2 * c (n + 2) - c (n + 1) + c n

def D (n) := c (n + 1) ^ 2 - c n * c (n + 2)

theorem P (n) (h : 4 ≤ n) : 9 ≤ c n ∧ 7 * c n ≤ 4 * c (n + 1) ∧ 25 * c (n + 1) ≤ 44 * c n ∧
    -3 * c n ≤ 10 * D n ∧ 10 * D n ≤ 3 * c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
  by_cases n < 8
  · interval_cases n <;> decide
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  have := ih k
  have := ih (k + 1)
  have := ih (k + 2)
  have := ih (k + 3)
  have : c (k + 4) = c (k + 3) + c (k + 2) + c k := by simp [c]; ring
  have : c (k + 5) = c (k + 4) + c (k + 3) + c (k + 1) := by simp [c]; ring
  have : D (k + 4) = D k - D (k + 1) - D (k + 2) := by simp [D, c]; ring
  simp only [add_assoc, Nat.reduceAdd] at *
  omega

theorem key (n) : (a n : ℤ) = c n - 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k h1 h2 =>
  have : 1 < c k ∧ 1 < c (k + 1) ∧ (c (k + 2) - 1) * (c k - 1) < (c (k + 1) - 1) ^ 2 ∧
      (c (k + 1) - 1) ^ 2 ≤ (c (k + 2) - 1) * (c k - 1) + (c k - 1) := by
    by_cases k < 4
    · interval_cases k <;> decide
    have := P k (by omega)
    have := P (k + 1) (by omega)
    unfold D at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rw [a, Int.natCast_ediv, Nat.cast_pred (pow_pos (by omega) 2), Nat.cast_pow, h1, h2,
    Int.ediv_eq_iff_of_pos (by omega)]
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a018918.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [key, c]
    ring
  ext n
  rw [show ((1 - X) * (1 - 2 * X + X ^ 2 - X ^ 3) : ℤ⟦X⟧) =
      1 - C 3 * X ^ 1 + C 3 * X ^ 2 - C 2 * X ^ 3 + X ^ 4 by simp; ring,
    show (3 - 3 * X + 2 * X ^ 2 - X ^ 3 : ℤ⟦X⟧) = C 3 - C 3 * X ^ 1 + C 2 * X ^ 2 - X ^ 3 by simp]
  simp only [sub_mul, add_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', coeff_C, coeff_X_pow]
  rcases n with _ | _ | _ | _ | k <;> simp [key, c]
  ring
