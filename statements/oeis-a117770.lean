import Mathlib

/-!
# OEIS A117770: Fibonacci numbers whose product of digits is a Fibonacci number

Source: https://oeis.org/A117770
Credit: Sudharsan Rajendiran

A117770 lists the Fibonacci numbers (A000045) for which the product of the decimal digits is a Fibonacci number.
The OEIS entry conjectures that all terms `> 21` have a 0 digit (i.e. are in A011540). We state:
for every index `k`, if the Fibonacci number `x` with index `k` satisfies `x > 21` and its product of
digits is a Fibonacci number, then 0 is one of its decimal digits.

Conventions: Fibonacci numbers `Nat.fib`; the product of digits of `x` is `(Nat.digits 10 x).prod`; a Fibonacci number is
`Nat.fib j` for some `j`.
-/

namespace OMA.S_oeis_a117770

/-- `x` is a Fibonacci number. -/
def IsFib (x : ℕ) : Prop := ∃ j : ℕ, x = Nat.fib j

theorem main :
    ∀ k : ℕ, 21 < Nat.fib k → IsFib (Nat.digits 10 (Nat.fib k)).prod →
      0 ∈ Nat.digits 10 (Nat.fib k) := by
  sorry

end OMA.S_oeis_a117770
