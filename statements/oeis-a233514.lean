import Mathlib

/-!
# A233514: Numbers n such that all numbers of the form Fib(n)/d + d are prime (or nonexistent), where Fib(n) is the n-th Fibonacci number and d is a nontrivial divisor of Fib(n).

Source: https://oeis.org/A233514
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A233514 (T. D. Noe, Jan 31 2014): Damir et al.
conjecture that this sequence is finite.

Conventions:
* The sequence has offset 1 (data 3, 4, 5, 7, 9, 11, 13, 15, 17, 23, 29, 43, ...).
* Fib(n) is `Nat.fib n`; a nontrivial divisor of Fib(n) is a divisor d with 1 < d < Fib(n). The
  terms are the n such that Fib(n)/d + d is prime for every nontrivial divisor d (vacuously true
  when there is none); the division is exact. `Finite` is `Set.Finite`. (The cases n = 1, 2 with
  Fib(n) = 1, not listed as terms, do not affect finiteness; they are excluded by requiring Fib(n)
  > 1.)
-/

namespace OMA.S_oeis_a233514

/-- The conjecture recorded in A233514. -/
theorem main : Set.Finite {n : ℕ | 1 < Nat.fib n ∧
    ∀ d : ℕ, d ∣ Nat.fib n → 1 < d → d < Nat.fib n → (Nat.fib n / d + d).Prime} := by
  sorry

end OMA.S_oeis_a233514
