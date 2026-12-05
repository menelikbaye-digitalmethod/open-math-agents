import Mathlib

/-!
# A005685: Number of Twopins positions.

Source: https://oeis.org/A005685
Credit: @nishanth83
Name: Nishanth Ulhas Nair

The entry gives the generating function
`-x^4 (x^7 + x^6 + x^5 + 2x^4 - x^3 + x^2 - 1) / ((x^4 + x^2 - 1)(x^2 - x + 1)(x^2 + x - 1))`,
conjectured by Simon Plouffe in his 1992 dissertation.

Definition of the sequence (R. K. Guy, "Anyone for Twopins?", in The Mathematical Gardner, 1981,
pp. 2-15; scan linked from https://oeis.org/A005251). A Twopins row is a row of `n` columns, each
holding two pins (`*`, here `true`) or one pin (`0`, here `false`). By Berlekamp's equivalences,
Guy only counts rows that have a `*` at either end and in which `0`s occur only in blocks of at
least three. A005685 is the sequence `v_n` of Table 2 with `k = 3`: the number of such rows with
`n` columns, not counting reflections as distinct.

Formalization notes:
* A row with `n` columns is a word `w : Fin n → Bool`. The block condition says that two
  consecutive `*`s are either adjacent or separated by at least three `0`s.
* Reflection is `w ∘ Fin.rev`. A row and its reflection are counted once: `a n` is the number
  of distinct sets `{w, w ∘ Fin.rev}` for admissible `w`.
* The entry has offset 4 and its data starts 1, 2, 3, 5, 7, 11, ... at `n = 4`. Guy's count is
  also 1 for `n = 1, 2, 3` (rows `*`, `**`, `***`), but the generating function starts at `x^4`,
  so the series below takes the coefficient `a n` only for `n ≥ 4` and `0` before.
* The generating function is stated as an identity of formal power series over `ℚ` with the
  denominator cleared.
-/

namespace OMA.S_oeis_a005685

open PowerSeries

/-- `w` is a Twopins position with `n` columns (`true` = two pins, `false` = one pin): it has a
column of two pins at either end, and one-pin columns occur only in blocks of at least three. -/
def IsPosition {n : ℕ} (w : Fin n → Bool) : Prop :=
  0 < n ∧ (∀ i : Fin n, (i.val = 0 ∨ i.val = n - 1) → w i = true) ∧
    ∀ i j : Fin n, i < j → w i = true → w j = true →
      (∀ k : Fin n, i < k → k < j → w k = false) → j.val = i.val + 1 ∨ i.val + 4 ≤ j.val

instance {n : ℕ} (w : Fin n → Bool) : Decidable (IsPosition w) := by
  unfold IsPosition; infer_instance

/-- The Twopins positions with `n` columns. -/
def positions (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun w => IsPosition w

/-- A005685: the number of Twopins positions with `n` columns, not counting reflections as
distinct. -/
def a (n : ℕ) : ℕ :=
  ((positions n).image fun w => ({w, w ∘ Fin.rev} : Finset (Fin n → Bool))).card

/-- Plouffe's generating function: `Sum_{n >= 4} a(n) x^n` times
`(x^4 + x^2 - 1)(x^2 - x + 1)(x^2 + x - 1)` equals `-x^4 (x^7 + x^6 + x^5 + 2x^4 - x^3 + x^2 - 1)`. -/
theorem main :
    PowerSeries.mk (fun n => if 4 ≤ n then (a n : ℚ) else 0) *
        ((X ^ 4 + X ^ 2 - 1) * (X ^ 2 - X + 1) * (X ^ 2 + X - 1)) =
      -X ^ 4 * (X ^ 7 + X ^ 6 + X ^ 5 + 2 * X ^ 4 - X ^ 3 + X ^ 2 - 1) := by
  sorry

end OMA.S_oeis_a005685
