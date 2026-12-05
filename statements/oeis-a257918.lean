import Mathlib

/-!
# OEIS A257918: differences d(n) of Rule 1 with a(1) = 2 and d(1) = 2

Source: https://oeis.org/A257918
Credit: Sudharsan Rajendiran

Rule 1 (Clark Kimberling): with `A(k) = {a(1), ..., a(k)}` and `D(k) = {d(1), ..., d(k)}`, start with
`k = 1` and given `a(1)`, `d(1)`. Step 1: if there is an integer `h < 0` with `a(k) + h` at least
`1` (see below), `h` not in `D(k)` and `a(k) + h` not in `A(k)`, let `d(k+1)` be the greatest such
`h` and `a(k+1) = a(k) + h`, and repeat Step 1; otherwise do Step 2. Step 2: let `h` be the least
positive integer not in `D(k)` with `a(k) + h` not in `A(k)`; let `a(k+1) = a(k) + h`,
`d(k+1) = h`, and go to Step 1. A257918 is the sequence `(d(n))` for `a(1) = 2`, `d(1) = 2` (the
associated `(a(n))` is A257882). The entry conjectures in general that `(d(n))` is a permutation of
the nonzero integers when `d(1) > 0`; we state this conjecture for this sequence's case
`a(1) = 2`, `d(1) = 2`.

Conventions: the entry writes the Step 1 range as `1 - a(k) < h < 0`; the data (for example
`a(2) = 1`, `d(2) = -1` from `a(1) = 2`) require `1 - a(k) ≤ h < 0`, i.e. `a(k+1) ≥ 1`, which we
use (it reproduces the listed terms). Writing `h = -m`, the greatest such `h` is minus the least
such `m ≥ 1`. The state `terms k` is the pair of lists `[a(1), ..., a(k+1)]` and
`[d(1), ..., d(k+1)]`; `d n` is the `n`-th difference (offset 1, junk `0` at `n = 0`).
-/

namespace OMA.S_oeis_a257918

open Classical in
/-- The next difference, given the lists `A` of terms and `D` of differences so far. -/
noncomputable def nextH (A D : List ℤ) : ℤ :=
  if ∃ m : ℕ, 1 ≤ m ∧ (m : ℤ) ≤ A.getLastD 0 - 1 ∧ -(m : ℤ) ∉ D ∧ A.getLastD 0 - m ∉ A then
    -((sInf {m : ℕ | 1 ≤ m ∧ (m : ℤ) ≤ A.getLastD 0 - 1 ∧ -(m : ℤ) ∉ D ∧
      A.getLastD 0 - m ∉ A} : ℕ) : ℤ)
  else
    ((sInf {h : ℕ | 1 ≤ h ∧ (h : ℤ) ∉ D ∧ A.getLastD 0 + h ∉ A} : ℕ) : ℤ)

/-- `terms k` is the pair `([a(1), ..., a(k+1)], [d(1), ..., d(k+1)])`. -/
noncomputable def terms : ℕ → List ℤ × List ℤ
  | 0 => ([2], [2])
  | k + 1 =>
    ((terms k).1 ++ [(terms k).1.getLastD 0 + nextH (terms k).1 (terms k).2],
      (terms k).2 ++ [nextH (terms k).1 (terms k).2])

/-- A257918(n), offset 1 (junk value `0` at `n = 0`). -/
noncomputable def d (n : ℕ) : ℤ :=
  (terms n).2.getD (n - 1) 0

theorem main : Set.BijOn d {n | 1 ≤ n} {z : ℤ | z ≠ 0} := by
  sorry

end OMA.S_oeis_a257918
