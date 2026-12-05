import Mathlib

/-!
# OEIS A297997: solution b(n) of a near-complementary equation

Source: https://oeis.org/A297997
Credit: Sudharsan Rajendiran

A297997 is the sequence `(b(n))` (offset 0) in the near-complementary equation
`a(n) = a(1) b(n-1) - a(0) b(n-2) + n` with `a(0) = 1`, `a(1) = 2`, `b(0) = 3`, `b(1) = 4`,
where `(b(n))` is the increasing sequence of positive integers not in `(a(n))`. With these
initial values the recurrence reads `a(n) = 2 b(n-1) - b(n-2) + n` for `n ≥ 2`.
The OEIS entry conjectures:
1. `1 ≤ b(k) - b(k-1) ≤ 3` for every `k ≥ 1`;
2. for each `d ∈ {1, 2, 3}`, `b(k) = b(k-1) + d` for infinitely many `k`.
We state both as a conjunction.

Conventions: the generation is encoded by a state `st k = (b(k), b(k+1), {a(0), ..., a(k+1)})`.
Passing from `st k` to `st (k+1)` computes `a(k+2) = 2 b(k+1) + (k+2) - b(k)` (the sequence `b` is
increasing, so the natural-number subtraction is exact), adds it to the set of `a`-values, and takes
`b(k+2)` to be the least integer greater than `b(k+1)` that is not among `a(0), ..., a(k+2)`
(as in the Mathematica program of the entry).
-/

namespace OMA.S_oeis_a297997

/-- The generation state `st k = (b(k), b(k+1), {a(0), ..., a(k+1)})`. -/
noncomputable def st : ℕ → ℕ × ℕ × Finset ℕ
  | 0 => (3, 4, {1, 2})
  | k + 1 =>
    let s := st k
    let A := insert (2 * s.2.1 + (k + 2) - s.1) s.2.2
    (s.2.1, sInf {m : ℕ | s.2.1 < m ∧ m ∉ A}, A)

/-- A297997(n) = b(n), for `n ≥ 0`. -/
noncomputable def b (n : ℕ) : ℕ := (st n).1

theorem main :
    (∀ k ≥ 1, b (k - 1) + 1 ≤ b k ∧ b k ≤ b (k - 1) + 3) ∧
      (∀ d ∈ ({1, 2, 3} : Finset ℕ), {k : ℕ | 1 ≤ k ∧ b k = b (k - 1) + d}.Infinite) := by
  sorry

end OMA.S_oeis_a297997
