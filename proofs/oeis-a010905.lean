import OMAStatements.S_oeis_a010905
import Mathlib

-- Credit: @ivillar
-- The invariant a(n+1)^2 - 4 a(n) a(n+1) + a(n)^2 = 1 makes the rounding exact.

open OMA.S_oeis_a010905

theorem step (x y : ℤ) (hx : 4 ≤ x) (h : y ^ 2 - 4 * x * y + x ^ 2 = 1) :
    ⌊(y : ℚ) ^ 2 / x + 1 / 2⌋ = 4 * y - x := by
  have : (4 : ℚ) ≤ x := by exact_mod_cast hx
  have : (y : ℚ) ^ 2 - 4 * x * y + x ^ 2 = 1 := by exact_mod_cast h
  rw [Int.floor_eq_iff, div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  push_cast
  constructor <;> linarith

theorem key (n : ℕ) : 4 ≤ a n ∧ a n ≤ a (n + 1) ∧ a (n + 1) ^ 2 - 4 * a n * a (n + 1) + a n ^ 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    have e : a (k + 1 + 1) = 4 * a (k + 1) - a k := step _ _ ih.1 ih.2.2
    rw [e]
    exact ⟨by linarith, by linarith, by linear_combination ih.2.2⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a010905.main := fun
  | m + 2, _ => step _ _ (key m).1 (key m).2.2
  | 0, h | 1, h => by omega
