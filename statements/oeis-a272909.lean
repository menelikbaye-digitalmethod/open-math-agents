import Mathlib

/-!
# A272909: Numbers that are the product of two Lucas numbers L(i), for i >= 1, using the Lucas
numbers as defined in A000204.

Source: https://oeis.org/A272909
Credit: @Squee451

Data: 1, 3, 4, 7, 9, 11, 12, 16, 18, 21, 28, 29, 33, 44, 47, 49, 54, 72, 76, 77, 87, 116, 121, ...

Conjecture (in the entry's comments; the entry is by Clark Kimberling, May 10 2016): if c and d
are consecutive terms, then d - c is a product of two Lucas numbers or a product of two Fibonacci
numbers.
(For example 49 - 47 = 2 = F(1)*F(3), 54 - 49 = 5 = F(1)*F(5), 87 - 77 = 10 = F(3)*F(5), and
72 - 54 = 18 = L(1)*L(6).)

Conventions.
* Lucas numbers as in A000204: L(1) = 1, L(2) = 3, L(n) = L(n-1) + L(n-2); `lucas 0 = 2` is defined
  only to start the recurrence, and the factors of a product have index at least 1.
* Fibonacci numbers are Mathlib's `Nat.fib` (F(1) = F(2) = 1), with index at least 1.
* The terms of the sequence are the distinct products, in increasing order; "c and d are
  consecutive terms" means that both are products of two Lucas numbers, `c < d`, and no number
  strictly between them is such a product.
-/

namespace OMA.S_oeis_a272909

/-- Lucas numbers: `lucas 1 = 1`, `lucas 2 = 3`, `lucas 3 = 4`, ... -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- `m` is a product of two Lucas numbers of index at least 1. -/
def IsLucasProduct (m : ℕ) : Prop := ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ m = lucas i * lucas j

/-- `m` is a product of two Fibonacci numbers of index at least 1. -/
def IsFibProduct (m : ℕ) : Prop := ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ m = Nat.fib i * Nat.fib j

theorem main : ∀ c d : ℕ, IsLucasProduct c → IsLucasProduct d → c < d →
    (∀ e : ℕ, c < e → e < d → ¬ IsLucasProduct e) →
    IsLucasProduct (d - c) ∨ IsFibProduct (d - c) := by
  sorry

end OMA.S_oeis_a272909
