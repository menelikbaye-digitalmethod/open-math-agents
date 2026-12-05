import Mathlib

/-!
# A233515: Fibonacci numbers whose index is in A233514.

Source: https://oeis.org/A233515
Credit: @trnorga

A233514 lists the `n` such that all numbers of the form `Fib(n)/d + d` are prime (or nonexistent),
where `Fib(n)` is the n-th Fibonacci number and `d` runs over the nontrivial divisors of `Fib(n)`.
A nontrivial divisor is a divisor `d` with `1 < d < Fib(n)`; when there is none the condition is
vacuously true, which is the source's `or nonexistent`, and is why the entry starts at `n = 3`.

The entry's comment records the conjecture:

  Damir et al. conjecture that this sequence is finite.

that is, only finitely many Fibonacci numbers `Fib(n)` with `n >= 3` satisfy the A233514 condition.
`main` states this for the set of values of the sequence, as the source does.

The first terms are 2, 3, 5, 13, 34, 89, 233, 610, 1597, 28657, 514229, ... (the prime Fibonacci
numbers A005478 together with 34 and 610, as the entry notes).
-/

namespace OMA.S_oeis_a233515

/-- `n` belongs to A233514: for every nontrivial divisor `d` of `Fib(n)`, i.e. every divisor `d`
with `1 < d < Fib(n)`, the number `Fib(n)/d + d` is prime. If `Fib(n)` has no nontrivial divisor
this holds vacuously, which is the source's `(or nonexistent)`. -/
def IsA233514 (n : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ Nat.fib n → 1 < d → d < Nat.fib n → (Nat.fib n / d + d).Prime

/-- A233515, the conjecture of Damir, Faye, Luca and Tall: the sequence of Fibonacci numbers whose
index is in A233514 is finite. -/
theorem main : Set.Finite {m : ℕ | ∃ n : ℕ, 3 ≤ n ∧ IsA233514 n ∧ Nat.fib n = m} := by
  sorry

end OMA.S_oeis_a233515
