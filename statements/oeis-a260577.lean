import Mathlib

/-!
# OEIS A260577: Numbers n with d(n + d(n)) < d(n)

Source: https://oeis.org/A260577
Credit: Sudharsan Rajendiran

A260577 (offset 1) lists the numbers `n` for which `d(n+d(n)) < d(n)`, where `d(n)` is the number
of divisors of `n`. Vladimir Shevelev conjectured (Jul 31 2015) that for every `x ≥ 6`, among the
first `x` terms, the terms divisible by 3 are never in the minority. We state this as: for every
`x ≥ 6`, at least half of the first `x` terms are divisible by 3, i.e. `x ≤ 2 c`, where `c` is the
number of terms among the first `x` that are divisible by 3.

Conventions: `d n = (Nat.divisors n).card`; terms are positive integers. The `i`-th term
(0-indexed) is `Nat.nth P i`, so the first `x` terms are `Nat.nth P i` for `i < x`. (Were the
sequence finite, `Nat.nth` would give `0` past its last term.)
-/

namespace OMA.S_oeis_a260577

/-- The number of divisors of `n`. -/
def d (n : ℕ) : ℕ := (Nat.divisors n).card

/-- The property defining A260577. -/
def P (n : ℕ) : Prop := 0 < n ∧ d (n + d n) < d n

theorem main : ∀ x : ℕ, 6 ≤ x →
    x ≤ 2 * ((Finset.range x).filter fun i => 3 ∣ Nat.nth P i).card := by
  sorry

end OMA.S_oeis_a260577
