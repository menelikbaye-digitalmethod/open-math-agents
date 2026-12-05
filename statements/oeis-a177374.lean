import Mathlib

/-!
# A177374: Fibonacci numbers whose decimal expansion does not contain any digit 8.

Source: https://oeis.org/A177374
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A177374 (Carmine Suriano, May 07 2010), first comment:
I suppose that the maximum number is Fib(142) having 30 digits.

Conventions:
* The sequence has offset 1 (data 1, 1, 2, 3, 5, 13, 21, 34, 55, 144, 233, 377, ...).
* Fib(n) is `Nat.fib n`; its decimal digits are `Nat.digits 10 (Nat.fib n)`. The claim that
  Fib(142) is the largest term says that every Fibonacci number whose decimal expansion has no
  digit 8 is at most Fib(142).
-/

namespace OMA.S_oeis_a177374

/-- The conjecture recorded in A177374. -/
theorem main : ∀ n : ℕ, 8 ∉ Nat.digits 10 (Nat.fib n) → Nat.fib n ≤ Nat.fib 142 := by
  sorry

end OMA.S_oeis_a177374
