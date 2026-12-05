import Mathlib

/-!
# A299638: Kimberling's conjectured bounds for the system of 5 complementary equations (sequence c)

Source: https://oeis.org/A299638
Credit: @kristianstoyl

A299638 (Clark Kimberling, Apr 22 2018), offset 0: "Solution (c(n)) of the system of 5 complementary equations
in Comments." The comments of the entry:

> Define sequences a(n), b(n), c(n), d(n) recursively, starting with a(0) = 1, b(0) = 2, c(0) = 3:
> a(n) = least new;
> b(n) = least new;
> c(n) = least new;
> d(n) = least new;
> e(n) = a(n) + b(n) + c(n) + d(n);
> where "least new k" means the least positive integer not yet placed.
>
> Conjecture: for all n >= 0,
> 0 <= 17n - 11 - 4 a(n) <= 4
> 0 <= 17n - 7 - 4 b(n) <= 4
> 0 <= 17n - 3 - 4 c(n) <= 3
> 0 <= 17n + 1 - 4 d(n) <= 3
> 0 <= 17n - 5 - e(n) <= 3

The same system and the same conjecture appear in the entries A299637 (sequence b) and A299641 (sequence d);
the definitions and the statement below are the ones of the merged statement `oeis-a299637`.

Conventions:
- `leastNew s` is the least positive integer not in the finite set `s` of the numbers placed so far.
- `state n` records `(a n, b n, c n, d n, e n, U)`, where `U` is the set of the numbers placed through step
  `n`. Step 0 is `a(0) = 1, b(0) = 2, c(0) = 3, d(0) = 4, e(0) = 10`, as in the entry's EXAMPLE table and
  Mathematica program. At step `n + 1` the numbers `a, b, c, d` are chosen one after the other as least new
  positive integers, and then `e = a + b + c + d` is placed.
- Index shift: the entry has offset 0 (its table starts `n: 0`, `c: 3`), but read literally at offset 0 the
  five expressions are `-15` at `n = 0` (for instance `17*0 - 3 - 4*3 = -15`), so the conjecture as printed
  fails at once. Counting the steps from 1, i.e. writing `n + 1` for `n` in the linear terms, the five
  expressions are all `2` at step 0 and stay within the conjectured bounds for a while; this is the reading
  used here (and in the merged sister statements). All five double inequalities are stated, as a
  conjunction, over the integers, for every `n : ℕ`.
- Under this reading the conjecture is still false: `c 26 = 113` (the 27th DATA term of A299638), so
  `17 * 27 - 3 - 4 * 113 = 4 > 3`. Under the literal reading it is false at `n = 0`. So the statement comes
  with a disproof.

Data check: a computable version of the recursion (a list of the placed numbers instead of the `sInf` over a
`Finset`) reproduces the 57 DATA terms of A299638 for `c 0 .. c 56` and the columns `n = 0..9` of the
EXAMPLE table for `a, b, c, d, e`.
-/

namespace OMA.S_oeis_a299638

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

noncomputable def b (n : ℕ) : ℕ := (state n).2.1
/-- OEIS A299638. -/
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

end OMA.S_oeis_a299638
