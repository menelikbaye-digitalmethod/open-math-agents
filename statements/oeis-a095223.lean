import Mathlib

/-!
# A095223: a(n) is the least Fibonacci number such that a(n) - a(n-1) is prime; a(0)=1.

Source: https://oeis.org/A095223
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A095223 (Amarnath Murthy, Jun 10 2004): Conjecture: The
sequence is infinite.

Conventions:
* The sequence has offset 0 (data 1, 3, 5, 8, 13, 144, 233, 2584, 4181, 46368, 75025, 14930352,
  ...).
* The sequence is infinite when every term exists, i.e. when there is an infinite sequence a(0),
  a(1), ... of natural numbers with a(0) = 1 such that each a(n+1) is the least Fibonacci number F
  (`Nat.fib k` for some k) for which F - a(n) is prime (`IsLeast`). The subtraction is the
  truncated one; when F <= a(n) its value 0 is not prime, as in the intended reading.
-/

namespace OMA.S_oeis_a095223

/-- The conjecture recorded in A095223. -/
theorem main : ∃ a : ℕ → ℕ, a 0 = 1 ∧
    ∀ n : ℕ, IsLeast {F : ℕ | (∃ k : ℕ, Nat.fib k = F) ∧ (F - a n).Prime} (a (n + 1)) := by
  sorry

end OMA.S_oeis_a095223
