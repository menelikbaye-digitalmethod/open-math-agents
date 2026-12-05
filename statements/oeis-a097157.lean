import Mathlib

/-!
# A097157: the only fixed points of f(x) = reverse(x) - maxdigit(x) are 0 and 89

Source: https://oeis.org/A097157
Credit: @ivillar

Status: open conjecture (Jason Earls, Aug 01 2004), as listed in the entry.

A097157 (offset 1, Jason Earls, Aug 01 2004): number of iterations of f(x) = reverse(x) - maxdigit(x)
needed for the numbers in A097155 to reach 89; data 0, 1, 2, 7, 5, 6, 4, 5, 3, 4, 1, 2, ...

Comment of the entry: 89 is the first number that will not reach zero under iteration of
f(x) = reverse(x) - maxdigit(x) since 98-9=89. It is conjectured that 0 and 89 are the only fixed
points of f.

Formalization notes:
* `f` acts on the nonnegative integers. `rev x` is the number whose decimal digits are those of x
  read backwards (leading zeros of the result drop out, so reverse(890) = 98, as in the example
  890 -> 89 of the entry); the digits are `Nat.digits 10 x`, least significant first.
* `maxDigit x` is the largest decimal digit of x (0 for x = 0).
* rev x and x have the same digit sum, and rev x contains every nonzero digit of x, so
  rev x >= maxdigit(x) and the natural subtraction in `f` is the true difference.
* `main` is the conjecture: for every x >= 0, f(x) = x exactly when x = 0 or x = 89. (The remark
  that 89 is the first number not reaching 0 is a stated fact, not part of the conjecture.)
-/

namespace OMA.S_oeis_a097157

/-- reverse(x): the decimal digits of x read backwards. -/
def rev (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 x).reverse

/-- maxdigit(x): the largest decimal digit of x, and 0 for x = 0. -/
def maxDigit (x : ℕ) : ℕ := (Nat.digits 10 x).foldr max 0

/-- f(x) = reverse(x) - maxdigit(x). -/
def f (x : ℕ) : ℕ := rev x - maxDigit x

/-- The conjecture of the entry: 0 and 89 are the only fixed points of f. -/
theorem main : ∀ x : ℕ, f x = x ↔ x = 0 ∨ x = 89 := by
  sorry

end OMA.S_oeis_a097157
