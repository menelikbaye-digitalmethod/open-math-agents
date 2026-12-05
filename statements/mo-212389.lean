import Mathlib

/-!
# MathOverflow 212389: number of distinct sign patterns of the split sums of a +-1 vector

Source: https://mathoverflow.net/questions/212389
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For v in {-1,1}^n put S_j = sum_{i<=j} v_i - sum_{i>j} v_i (0 <= j <= n-1) and T_j = 1 if S_j > 0
and 0 otherwise. The question asks for the number of different vectors T over all 2^n vectors v.
The asker conjectures the values 3, 8, 11, 22, 31 for n = 2, ..., 6.

Formalization notes:
* This formalizes only the finite computation of the counts for n = 2, ..., 8: the values
  3, 8, 11, 22, 31 for n = 2..6 stated in the question, plus the values 58 and 83 for n = 7, 8.
  The general formula for n is not claimed.
* A vector v is a function `Fin n → Bool` (true = +1, false = -1); `T v` is the pattern of the
  Booleans `0 < S_j`; `count n` is the cardinality of the set of patterns.
* Control from the question: v = (-1, 1, 1) gives S = (-3, -1, 1) and T = (0, 0, 1) (checked by an `example`).
-/

namespace OMA.S_mo_212389

/-- The sign `±1` of a Boolean. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- `S_j = ∑_{i ≤ j} v_i - ∑_{i > j} v_i`. -/
def S {n : ℕ} (v : Fin n → Bool) (j : Fin n) : ℤ :=
  ∑ i : Fin n, if i ≤ j then sgn (v i) else - sgn (v i)

/-- The pattern `T_j = [S_j > 0]`. -/
def T {n : ℕ} (v : Fin n → Bool) : Fin n → Bool := fun j => decide (0 < S v j)

/-- The number of different patterns `T` over all `2^n` vectors `v`. -/
def count (n : ℕ) : ℕ := (Finset.univ.image (T : (Fin n → Bool) → Fin n → Bool)).card

example : S (![false, true, true] : Fin 3 → Bool) = ![-3, -1, 1] ∧
    T (![false, true, true] : Fin 3 → Bool) = ![false, false, true] := by decide +kernel

theorem main : count 2 = 3 ∧ count 3 = 8 ∧ count 4 = 11 ∧ count 5 = 22 ∧ count 6 = 31 ∧
    count 7 = 58 ∧ count 8 = 83 := by sorry

end OMA.S_mo_212389
