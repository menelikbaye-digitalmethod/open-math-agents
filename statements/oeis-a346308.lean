import Mathlib

/-!
# A346308: Intersection of Beatty sequences for sqrt(2) and sqrt(3)

Source: https://oeis.org/A346308
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

The Beatty sequence of `r` is `floor(k r)`, `k = 1, 2, 3, ...`: for `sqrt(2)` it is
1, 2, 4, 5, 7, 8, 9, 11, 12, 14, ... and for `sqrt(3)` it is 1, 3, 5, 6, 8, 10, 12, 13, 15, ...
The sequence A346308 (offset 1) lists the numbers that are in both, in increasing order:
1, 5, 8, 12, 15, 19, 22, 24, 25, 29, ...

Let `d(n) = a(n) - A022840(n)`, where `A022840(n) = floor(n sqrt(6))` is the Beatty sequence
for `sqrt(6)` (2, 4, 7, 9, 12, ...). Conjecture (OEIS comment): `(d(n))` is unbounded below and
above, and `d(n) = 0` for infinitely many `n`.

Formalization notes:
* `a n` for `n >= 1` is `Nat.nth` of the membership predicate of the intersection at index
  `n - 1`, so `a 1 = 1` is its least element, in agreement with the offset 1 of the entry.
  The value at `n = 0` is not used: every clause of the statement asks for `n >= 1`.
* `d` takes integer values: it starts -1, 1, 1, 3, 3, 5, 5, 5, 3, 5, ...
-/

namespace OMA.S_oeis_a346308

/-- Membership in the Beatty sequence `floor(k r)`, `k ≥ 1`. -/
def InBeatty (r : ℝ) (m : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ m = ⌊(k : ℝ) * r⌋₊

/-- A346308(n) for `n ≥ 1`: the `n`-th common term of the Beatty sequences of `√2` and `√3`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun m : ℕ => InBeatty (Real.sqrt 2) m ∧ InBeatty (Real.sqrt 3) m) (n - 1)

/-- `d(n) = a(n) - floor(n √6)`. -/
noncomputable def d (n : ℕ) : ℤ :=
  (a n : ℤ) - ⌊(n : ℝ) * Real.sqrt 6⌋

/-- `d` is unbounded below and above, and vanishes infinitely often. -/
theorem main :
    (∀ B : ℤ, ∃ n : ℕ, 0 < n ∧ d n < B) ∧ (∀ B : ℤ, ∃ n : ℕ, 0 < n ∧ B < d n) ∧
      {n : ℕ | 0 < n ∧ d n = 0}.Infinite := by
  sorry

end OMA.S_oeis_a346308
