import Mathlib

/-!
# A158470: Numbers k such that prime(k-1) + 7 is square and equal to prime(k+1) - 1.

Source: https://oeis.org/A158470 (OEIS Foundation, CC BY-SA 4.0).
Credit: @ceejcake

Entry, data: 11, 105, 210, 4352, 13631, 171030, 206287, 482817, 507376, 669211, 1043655, ...
Example: for k = 11, prime(10) = 29, 29 + 7 = 36 = prime(12) - 1 = 37 - 1.

Conjecture (comment in the entry): If the condition holds, prime(k-1) and prime(k) are twin
primes. These are of the form 10m+9 and 10m+1. I.e., the last digits are 9 and 1.
(The entry follows it with an argument, This is true because ..., which takes for granted that
prime(k) = prime(k-1) + 2; the entry also calls the sequence a calculation of the conjecture.)

Formalization notes:
* prime(j) is the j-th prime, prime(1) = 2, i.e. `Nat.nth Nat.Prime (j - 1)`.
* The condition needs k ≥ 2 so that prime(k-1) exists; it is: prime(k-1) + 7 = s^2 for some s,
  and prime(k-1) + 7 = prime(k+1) - 1.
* The conclusion: prime(k) = prime(k-1) + 2 (twin primes), prime(k-1) ≡ 9 (mod 10) and
  prime(k) ≡ 1 (mod 10).
-/

namespace OMA.S_oeis_a158470

/-- prime(j), the j-th prime (prime(1) = 2). -/
noncomputable def prime (j : ℕ) : ℕ := Nat.nth Nat.Prime (j - 1)

theorem main : ∀ k : ℕ, 2 ≤ k →
    (∃ s : ℕ, prime (k - 1) + 7 = s ^ 2) → prime (k - 1) + 7 = prime (k + 1) - 1 →
    prime k = prime (k - 1) + 2 ∧ prime (k - 1) % 10 = 9 ∧ prime k % 10 = 1 := by
  sorry

end OMA.S_oeis_a158470
