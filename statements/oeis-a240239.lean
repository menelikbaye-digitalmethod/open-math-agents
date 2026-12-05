import Mathlib

/-!
# OEIS A240239: a(n) never ends with the digit 5

Source: https://oeis.org/A240239

Credit: @max-otc

Claim: a(n) is half the integer nearest A135952(n)/A240238(n), where A135952(n) = q runs over the primes dividing composite Fibonacci(p) with p prime, in increasing order, and A240238(n) = p. Such a q is 2kp+1 or 2kp-1, and a(n) = k. The conjecture is that k is never congruent to 5 mod 10.
Convention: the sequence is stated through its terms. For every prime p with Fibonacci p not prime, every prime q dividing Fibonacci p, and every k with q = 2kp+1 or q = 2kp-1, we claim k % 10 ≠ 5. This is the same as the claim for all n ≥ 1.
-/

namespace OMA.S_oeis_a240239

/-- `q` is a term of A135952 with associated prime index `p` (A240238): `p` is prime, Fibonacci p is composite, and the prime `q` divides it. -/
def IsPair (q p : ℕ) : Prop :=
  p.Prime ∧ ¬ (Nat.fib p).Prime ∧ q.Prime ∧ q ∣ Nat.fib p

theorem main : ∀ q p k : ℕ, IsPair q p → (q = 2 * k * p + 1 ∨ q = 2 * k * p - 1) → k % 10 ≠ 5 := by
  sorry

end OMA.S_oeis_a240239
