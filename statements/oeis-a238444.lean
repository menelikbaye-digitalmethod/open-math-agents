import Mathlib

/-!
# A238444: counting i with p | i! + (p-1)!/i!

Source: https://oeis.org/A238444
Credit: @jarrettbranch

A238444: `a(n)` is the number of (not necessarily distinct) integers `i! + (prime(n)-1)!/i!`,
`i = 1, 2, ..., prime(n)-2`, which are divisible by `prime(n)`: `0, 1, 2, 3, 3, 2, 4, ...`. The
entry records: *Conjecture: There are infinitely many n for which a(n)=2 (the sequence of
corresponding primes is A238460).*

Conventions:
* For a prime `p`, `count p` is the number of `i` with `1 ≤ i ≤ p - 2` and
  `p ∣ i! + (p-1)!/i!` (the division is exact since `i ≤ p - 1`). "Not necessarily distinct" means
  that the indices `i` are counted.
* `a(n) = count (prime n)`, so the conjecture says there are infinitely many primes `p` with
  `count p = 2`.
-/

namespace OMA.S_oeis_a238444

/-- The number of `i ∈ [1, p-2]` with `p ∣ i! + (p-1)!/i!`. -/
def count (p : ℕ) : ℕ :=
  ((Finset.Icc 1 (p - 2)).filter
    (fun i => p ∣ i.factorial + (p - 1).factorial / i.factorial)).card

/-- OEIS A238444 conjecture: `a(n) = 2` for infinitely many `n`. -/
theorem main : {p : ℕ | p.Prime ∧ count p = 2}.Infinite := by
  sorry

end OMA.S_oeis_a238444
