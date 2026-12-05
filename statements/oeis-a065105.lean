import Mathlib

/-!
# A065105: Pe's conjecture on the gaps between numbers that are not products of Fibonacci numbers

Source: https://oeis.org/A065105
Credit: @ivillar

Status: false as stated (counterexample n = 28: a(28) = 62 and a(29) = 66, so a(29) - a(28) = 4 > 3,
while 63 = 3*21, 64 = 8*8 and 65 = 5*13 are products of Fibonacci numbers), kept as the target of a
disproof.

A065105 (offset 1, Joseph L. Pe, Nov 20 2001): numbers not expressible as a product of Fibonacci
numbers; data 7, 11, 14, 17, 19, 22, 23, 28, 29, 31, 33, 35, 37, 38, 41, 43, 44, 46, 47, 49, 51, 53,
56, 57, 58, 59, 61, 62, 66, 67, ...

Comment of the entry (by its author): I conjecture that for this sequence, a(n + 1) - a(n) <= 5 for
all n; and a(n + 1) - a(n) <= 3 for n >= 8.

Formalization notes:
* A Fibonacci number is `Nat.fib k` for some k. A number m is a product of Fibonacci numbers when
  m is the product of a finite list of Fibonacci numbers (a single Fibonacci number, and the empty
  product 1, included); the terms are the positive integers that are not such products.
* `a n` (n >= 1) is the n-th term in increasing order (`Nat.nth` counts from 0); the sequence is
  increasing, so the natural difference a(n+1) - a(n) is the true difference.
* `main` is the conjecture as published, the conjunction of both bounds. Its second part fails at
  n = 28, as the data of the entry show.
-/

namespace OMA.S_oeis_a065105

/-- m is a product of Fibonacci numbers. -/
def IsFibProduct (m : ℕ) : Prop :=
  ∃ l : List ℕ, (∀ f ∈ l, ∃ k : ℕ, Nat.fib k = f) ∧ l.prod = m

/-- A065105(n), n >= 1: the n-th positive integer that is not a product of Fibonacci numbers. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun m => 0 < m ∧ ¬ IsFibProduct m) (n - 1)

/-- Pe's conjecture: a(n+1) - a(n) <= 5 for all n >= 1, and a(n+1) - a(n) <= 3 for n >= 8. -/
theorem main : (∀ n : ℕ, 1 ≤ n → a (n + 1) - a n ≤ 5) ∧
    (∀ n : ℕ, 8 ≤ n → a (n + 1) - a n ≤ 3) := by
  sorry

end OMA.S_oeis_a065105
