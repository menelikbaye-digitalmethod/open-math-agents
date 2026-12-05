import Mathlib

/-!
# A247940: Least integer m > n such that m + n divides L(m) + L(n), where L(k) refers to the Lucas number A000032(k).

Source: https://oeis.org/A247940
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A247940 (Zhi-Wei Sun, Sep 27 2014): Conjecture: Let A
be any integer not congruent to 3 modulo 6. Define v(0) = 2, v(1) = A, and v(n+1) = A*v(n) +
v(n-1) for n > 0. Then, for any integer n > 0, there are infinitely many positive integers m such
that m + n divides v(m) + v(n).

Conventions:
* The sequence has offset 1 (data 5, 5, 15, 5, 19, 30, 17, 19, 15, 13, 13, 24, ...).
* The sequence v depends on the integer A and is the helper `v A`, with integer values;
  divisibility is in `ℤ`. `A not congruent to 3 modulo 6` is the negation of `Int.ModEq`. The
  terms of the OEIS sequence concern A = 1.
-/

namespace OMA.S_oeis_a247940

/-- The sequence v(0) = 2, v(1) = A, v(n+1) = A*v(n) + v(n-1). -/
def v (A : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => A
  | (n + 2) => A * v A (n + 1) + v A n

/-- The conjecture recorded in A247940. -/
theorem main : ∀ A : ℤ, ¬ A ≡ 3 [ZMOD 6] → ∀ n : ℕ, 0 < n →
    Set.Infinite {m : ℕ | 0 < m ∧ ((m : ℤ) + n) ∣ v A m + v A n} := by
  sorry

end OMA.S_oeis_a247940
