import Mathlib

/-!
# A322004: index of the smallest Fibonacci number above `n` whose difference with `n` is prime

Source: https://oeis.org/A322004
Credit: @trnorga

The entry reads: `Index i of the smallest Fibonacci number > n such that Fib(i) - n is a
prime, or 0 if no such index exists.` The Fibonacci numbers are A000045 with `Fib 0 = 0`,
`Fib 1 = 1`, `Fib 2 = 1`, `Fib 3 = 2`, ... (so the smallest Fibonacci number above `0` is
`Fib 2 = 1`, which is not prime, and the first usable one there is `Fib 3 = 2`).

The comment in the entry states the content: `The present sequence shows that any number is
the difference of a Fibonacci number and a prime, or such that n + some prime = some
Fibonacci number.` Equivalently the value `0` (recorded by the entry when no index exists)
never occurs. That is the claim stated below: for every `n` there is an index `i` with
`Fib i > n` and `Fib i - n` prime. No minimality of `i` is asserted (the entry's `a(n)` is
the least such index; the open question is only whether one exists at all).

Checked against the entry's data out of band: the definition reproduces `a(0), ..., a(19) =
3, 4, 5, 5, 8, 6, 6, 12, 7, 15, 7, 7, 10, 12, 8, 9, 8, 9, 8, 8`, and the b-file values
`a(25) = 102`, `a(155) = 954`, `a(523) = 675`, `a(596) = 932`, `a(1000) = 19` all satisfy
`Fib(a(n)) > n` and `Fib(a(n)) - n` prime. The b-file (n = 0..5000) contains no zero.
-/

namespace OMA.S_oeis_a322004

/-- `n` is the difference of a Fibonacci number and a prime, with the Fibonacci number
strictly above `n`: `i` is the index witnessing this, as in A322004. -/
def FibPrimeRep (n i : ℕ) : Prop := n < Nat.fib i ∧ (Nat.fib i - n).Prime

theorem main : ∀ n : ℕ, ∃ i : ℕ, FibPrimeRep n i := by
  sorry

end OMA.S_oeis_a322004
