import Mathlib

/-!
# OEIS A335716: pi(pi(n)) minus pi of the running sum takes every value

Source: https://oeis.org/A335716 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) = pi(pi(n)) - pi(Sum_{k=1..n-1} a(k)) with a(1) = 0 (offset 1, data 0, 0, 1, 1, 1,
0, 0, 0, 0, 0, 1, 1, ...; for example a(10861) = 216 - 214 = 2).

Conjecture (from the entry): a(n) hits every nonnegative integer.

Formalization notes:
* pi is `Nat.primeCounting`. `vals n` is the list [a(1), ..., a(n+1)] of integers, and `a n`
  is its last entry `vals (n - 1)`.
* The running sum is taken in ℤ and passed to pi through `Int.toNat`, so a negative sum would
  count as 0 (pi of a negative number is 0); in the data the sums are nonnegative.
-/

namespace OMA.S_oeis_a335716

/-- `vals n = [a(1), ..., a(n+1)]`. -/
def vals : ℕ → List ℤ
  | 0 => [0]
  | n + 1 =>
    let t := vals n
    t ++ [((Nat.primeCounting (Nat.primeCounting (n + 2)) : ℕ) : ℤ) -
      ((Nat.primeCounting t.sum.toNat : ℕ) : ℤ)]

/-- A335716(n), for n ≥ 1. -/
def a (n : ℕ) : ℤ := (vals (n - 1)).getLastD 0

/-- Every nonnegative integer is a value of A335716. -/
theorem main : ∀ m : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a335716
