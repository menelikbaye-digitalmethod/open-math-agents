import Mathlib

/-!
# A247937: Least integer m > n such that m + n divides F(m) + F(n), where F(k) refers to the Fibonacci number A000045(k).

Source: https://oeis.org/A247937
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A247937 (Zhi-Wei Sun, Sep 27 2014): Conjecture: Let A
be any integer not congruent to 3 modulo 6. Define u(0) = 0, u(1) = 1, and u(n+1) = A*u(n) +
u(n-1) for n > 0. Then, for any integer n > 0, there are infinitely many positive integers m such
that m + n divides u(m) + u(n).

Conventions:
* The sequence has offset 1 (data 5, 22, 9, 8, 8, 18, 10, 16, 21, 14, 35, 24, ...).
* The sequence u depends on the integer A and is the helper `u A`, with integer values;
  divisibility is in `ℤ`. `A not congruent to 3 modulo 6` is the negation of `Int.ModEq`. The
  terms of the OEIS sequence concern A = 1.
-/

namespace OMA.S_oeis_a247937

/-- The sequence u(0) = 0, u(1) = 1, u(n+1) = A*u(n) + u(n-1). -/
def u (A : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => A * u A (n + 1) + u A n

/-- The conjecture recorded in A247937. -/
theorem main : ∀ A : ℤ, ¬ A ≡ 3 [ZMOD 6] → ∀ n : ℕ, 0 < n →
    Set.Infinite {m : ℕ | 0 < m ∧ ((m : ℤ) + n) ∣ u A m + u A n} := by
  sorry

end OMA.S_oeis_a247937
