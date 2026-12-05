import Mathlib

/-!
# OEIS A322341: the number of digits used up to a(n) is a multiple of a(n)

Source: https://oeis.org/A322341
Credit: Sudharsan Rajendiran

A322341: the number of digits used in the sequence up to `a(n)` (`a(n)` included) is a multiple of
`a(n)`. The sequence starts with `a(1) = 1` and is always extended with the smallest integer not yet
present in the sequence that does not lead to a contradiction. The OEIS entry conjectures that the
sequence is a permutation of the positive integers (after 20000 terms the smallest missing numbers
are 2550, 2625, 3365, 3385, 3399).

Conventions: digits are decimal, counted by `(Nat.digits 10 m).length`. The greedy step takes the
least positive `m` not yet used such that `m` divides the total digit count of the terms so far plus
the digits of `m` (this reproduces the listed data; a valid `m` always exists, e.g. the `m` with
`m - (number of digits of m)` equal to the digit count so far). `pre n` is `[a(1), ..., a(n)]` and
`a 0 = 0` is a junk value (offset 1). The permutation claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a322341

/-- The number of decimal digits of `m`. -/
def ndig (m : ℕ) : ℕ := (Nat.digits 10 m).length

/-- The next term after the list `L` of terms so far. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ m ∣ (L.map ndig).sum + ndig m}

/-- `pre n = [a(1), ..., a(n)]`. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- A322341(n) for `n ≥ 1` (junk value `0` at `n = 0`). -/
noncomputable def a (n : ℕ) : ℕ := (pre n).getLastD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a322341
