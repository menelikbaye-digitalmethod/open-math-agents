import Mathlib

/-!
# A299637: Solution (b(n)) of the system of 5 complementary equations in Comments.

Source: https://oeis.org/A299637
Credit: @VestigeClub

## The conjecture

OEIS A299637 (offset 0) is the sequence `b(n)` = `2, 6, 11, 15, 19, 23, 28, 32, 36, 40, 44, 49, ...`
defined by the system of 5 complementary equations (Clark Kimberling):

> Define sequences a(n), b(n), c(n), d(n) recursively, starting with a(0) = 1, b(0) = 2, c(0) = 3:
> a(n) = least new;
> b(n) = least new;
> c(n) = least new;
> d(n) = least new;
> e(n) = a(n) + b(n) + c(n) + d(n);
> where 'least new k' means the least positive integer not yet placed.
>
> Conjecture: for all n >= 0,
> 0 <= 17n - 11 - 4 a(n) <= 4
> 0 <= 17n - 7 - 4 b(n) <= 4
> 0 <= 17n - 3 - 4 c(n) <= 3
> 0 <= 17n + 1 - 4 d(n) <= 3
> 0 <= 17n - 5 - e(n) <= 3

## Formalization notes

* `leastNew s` is the least positive integer not in the finite set `s` of already-placed numbers.
* `state n` records `(a n, b n, c n, d n, e n, U)` where `U` is the finite set of numbers placed
  through step `n`. At step `0`, `a(0) = 1`, `b(0) = 2`, `c(0) = 3`, `d(0) = 4` (least new),
  and `e(0) = 1 + 2 + 3 + 4 = 10` (matching the Mathematica program in the entry).
  At step `n + 1`, `a, b, c, d` are chosen sequentially as least new positive integers, and
  `e = a + b + c + d` is placed.
* Index shift (same convention as sister entry A297465): with offset 0, the five expressions
  evaluated literally at `n = 0` give `-15, -15, -15, -15, -15` and are shifted by `-17` at every
  step. Counting steps from 1 (substituting `n + 1` for `n` in the linear terms) gives
  `17(n+1) - 11 - 4 a(n) = 2`, `17(n+1) - 7 - 4 b(n) = 2`, `17(n+1) - 3 - 4 c(n) = 2`,
  `17(n+1) + 1 - 4 d(n) = 2`, `17(n+1) - 5 - e(n) = 2` at `n = 0`. Thus `theorem main` states
  the five conjectured double inequalities in `ℤ` with `((n : ℤ) + 1)` for all `n : ℕ`.
-/

namespace OMA.S_oeis_a299637

/-- The least positive integer not in the finite set `s`. -/
noncomputable def leastNew (s : Finset ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ k ∉ s}

/-- State after step `n`: `(a n, b n, c n, d n, e n, set of placed numbers)`. -/
noncomputable def state : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × Finset ℕ
  | 0 => (1, 2, 3, 4, 10, {1, 2, 3, 4, 10})
  | n + 1 =>
    let U := (state n).2.2.2.2.2
    let A := leastNew U
    let B := leastNew (insert A U)
    let C := leastNew (insert B (insert A U))
    let D := leastNew (insert C (insert B (insert A U)))
    let E := A + B + C + D
    (A, B, C, D, E, insert E (insert D (insert C (insert B (insert A U)))))

noncomputable def a (n : ℕ) : ℕ := (state n).1
/-- OEIS A299637. -/
noncomputable def b (n : ℕ) : ℕ := (state n).2.1
noncomputable def c (n : ℕ) : ℕ := (state n).2.2.1
noncomputable def d (n : ℕ) : ℕ := (state n).2.2.2.1
noncomputable def e (n : ℕ) : ℕ := (state n).2.2.2.2.1

theorem main : ∀ n : ℕ,
    (0 ≤ 17 * ((n : ℤ) + 1) - 11 - 4 * (a n : ℤ) ∧
      17 * ((n : ℤ) + 1) - 11 - 4 * (a n : ℤ) ≤ 4) ∧
    (0 ≤ 17 * ((n : ℤ) + 1) - 7 - 4 * (b n : ℤ) ∧
      17 * ((n : ℤ) + 1) - 7 - 4 * (b n : ℤ) ≤ 4) ∧
    (0 ≤ 17 * ((n : ℤ) + 1) - 3 - 4 * (c n : ℤ) ∧
      17 * ((n : ℤ) + 1) - 3 - 4 * (c n : ℤ) ≤ 3) ∧
    (0 ≤ 17 * ((n : ℤ) + 1) + 1 - 4 * (d n : ℤ) ∧
      17 * ((n : ℤ) + 1) + 1 - 4 * (d n : ℤ) ≤ 3) ∧
    (0 ≤ 17 * ((n : ℤ) + 1) - 5 - (e n : ℤ) ∧
      17 * ((n : ℤ) + 1) - 5 - (e n : ℤ) ≤ 3) := by
  sorry

end OMA.S_oeis_a299637
