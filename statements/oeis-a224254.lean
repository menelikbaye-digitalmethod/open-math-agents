import Mathlib

/-!
# A224254: full cycle lengths of the Collatz map on the integers

Source: https://oeis.org/A224254
Credit: @trnorga

`a(n)` (OEIS A224254) is the length of the cycle that the Collatz map

  `T x = x / 2` if `x` is even, `T x = 3 * x + 1` if `x` is odd

eventually enters when it is iterated from `-n`. For instance `a(1) = 2` from `-1 -> -2 -> -1`,
`a(5) = 5` from `-5 -> -14 -> -7 -> -20 -> -10 -> -5`, and `a(17) = 18` from the cycle through
`-17` (see the examples in the entry).

The entry's comment records the conjecture, with A121510 as reference, that over the integers the
full cycle lengths of `T` are exactly `1, 2, 3, 5, 18`: length `1` from the fixed point `0`,
length `3` from the cycle `1 -> 4 -> 2 -> 1`, and the negative cycles of lengths `2`, `5` and
`18` exhibited above. In other words, the Collatz map has no cycles beyond these five.

`main` states exactly that: a positive integer `L` is the full length of a cycle of `T` if and
only if `L` is one of `1, 2, 3, 5, 18`. The forward implication is the open part (it is unknown
whether further cycles exist, in either sign); the backward implication is witnessed by the five
cycles `0`, `1 -> 4 -> 2`, `-1 -> -2`, `-5 -> -14 -> -7 -> -20 -> -10` and the `18`-cycle
through `-17`.

Checked: `a` reproduces all 81 terms of the b-file `b224254.txt` (which records only the lengths
`2`, `5` and `18`, the ones reached from negative starting points), and every orbit of `T`
starting at an integer `x` with `|x| <= 200000` has full period in `{1, 2, 3, 5, 18}`.
-/

namespace OMA.S_oeis_a224254

/-- The Collatz map on `Z`: halve an even integer, otherwise send `x` to `3 * x + 1`. -/
def T (x : ℤ) : ℤ :=
  if Even x then x / 2 else 3 * x + 1

/-- `L` is the full length of a cycle of the Collatz map: some integer returns to itself after
exactly `L` steps and after no smaller positive number of steps. -/
def IsFullCycleLength (L : ℕ) : Prop :=
  ∃ x : ℤ, T^[L] x = x ∧ ∀ k : ℕ, 0 < k → k < L → T^[k] x ≠ x

/-- OEIS A224254: the length of the cycle reached when the Collatz map is iterated from `-n`
(and `0` if no repetition ever occurs). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {L : ℕ | 0 < L ∧ ∃ i : ℕ, T^[i + L] (-(n : ℤ)) = T^[i] (-(n : ℤ))}

/-- The conjecture of OEIS A224254: the full cycle lengths of the Collatz map on the integers
are exactly `1, 2, 3, 5, 18`. -/
theorem main :
    ∀ L : ℕ, 0 < L → (IsFullCycleLength L ↔ L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 5 ∨ L = 18) := by
  sorry

end OMA.S_oeis_a224254
