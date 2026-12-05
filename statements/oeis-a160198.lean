import Mathlib

/-!
# OEIS A160198: least k at which the reduced Collatz orbit of 2n+1 drops below 2n+1 or loses Hamming weight

Source: https://oeis.org/A160198
Credit: @trnorga

A160198(n) = min(A122458(n), A159885(n)), offset 1. Following the entry's Mathematica and PARI
programs, `a n` counts the iterations of the reduced Collatz map

`f m = (3 * (m / 2) + 2) / A006519 (3 * (m / 2) + 2)`  (`m` odd; A006519 is the largest power of 2
dividing its argument, A000265 is the odd part)

applied to `u = 2n+1` while `2n+1 <= u` and `A000120 (2n+1) <= A000120 u`, where A000120 is the
number of 1s in the binary expansion; `a n` is the number of steps taken, i.e. the first `k` at
which `u < 2n+1` or `A000120 u < A000120 (2n+1)`.

The entry states: `Using induction, one can prove that the Collatz (3x+1)-conjecture follows from
the finiteness of a(n) for every n.` So for every `n >= 1` the termination of this loop - the
existence of `a n` - is a conjecture from which Collatz follows, and that is what `main` states.

Conventions: at `k = 0` neither exit test holds (`u = 2n+1` is not below itself and its weight is
not below itself), so the witness `k` of `main` is automatically positive. `f` is applied only to
odd numbers; for odd `m = 2j+1` we have `m / 2 = j`, as in the entry's program, and `f m` is again
odd. `n` starts at 1, as in the entry's offset.
-/

namespace OMA.S_oeis_a160198

/-- A000120(n): the number of 1s in the binary expansion of `n`. -/
def hammingWeight (n : ℕ) : ℕ := (Nat.bitIndices n).length

/-- A000265(m): the largest odd divisor of `m` (`oddPart 0 = 0`). -/
noncomputable def oddPart (m : ℕ) : ℕ := m / 2 ^ padicValNat 2 m

/-- The reduced Collatz step on an odd `m`: `3 * ((m - 1) / 2) + 2` with all factors of 2 removed. -/
noncomputable def f (m : ℕ) : ℕ := oddPart (3 * (m / 2) + 2)

/-- The conjecture recorded in A160198: `a n` is finite for every `n >= 1`, i.e. the reduced
Collatz orbit of `2n+1` eventually drops below `2n+1` or loses Hamming weight. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ,
    f^[k] (2 * n + 1) < 2 * n + 1 ∨
      hammingWeight (f^[k] (2 * n + 1)) < hammingWeight (2 * n + 1) := by
  sorry

end OMA.S_oeis_a160198
