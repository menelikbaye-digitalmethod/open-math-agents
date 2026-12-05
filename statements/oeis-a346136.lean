import Mathlib

/-!
# A346136: iterations of the map A346063 starting at the n-th prime

Source: https://oeis.org/A346136
-- Credit: @julianibarz

Statement:
Conjecture: the sequence is infinite.

The sequence a(n) counts, for the n-th prime p, how many times the step
p -> p^2 - 1 is applied when one iterates m -> m^2 - 1 (m prime) and
m -> floor(m/2) (m composite) starting from p, until a value at most 2 is reached
(this is exactly the Python and PARI programs of the entry). The sequence being
infinite means a(n) is defined for every n, i.e. the process terminates for every
prime start.

Conventions:
- Offset 1: a(1) = 0 for prime(1) = 2; prime(n) is Nat.nth Nat.Prime (n - 1).
- step m = m*m - 1 if m is prime, else m / 2 (floor division), as in the
  Python program; the PARI version halves only until a prime or a value at most 3
  is met, which gives the same trajectory through primes.
- The name says reach 1, but both programs stop once the value is at most 2
  (the trajectory always reaches 2, never 1 directly); we follow the programs.
- a(n) is defined (finite) iff some iterate step^[k] (prime(n)) is at most 2,
  so the conjecture is stated as: for every n at least 1, such a k exists.
-/

namespace OMA.S_oeis_a346136

/-- One step of the process: square minus one at a prime, floor-halve otherwise. -/
def step (m : ℕ) : ℕ := if m.Prime then m * m - 1 else m / 2

/-- The n-th prime with offset 1 (prime 1 = 2). -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, step^[k] (prime n) ≤ 2 := by
  sorry

end OMA.S_oeis_a346136
