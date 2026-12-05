import Mathlib

/-!
# A080208: a(n) is the least k such that the generalized Fermat number (k+1)^(2^n) + k^(2^n) is prime.

Source: https://oeis.org/A080208
Credit: @g-wimmer

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a080208

-- OEIS A080208 defines a(n) as the least k such that (k+1)^(2^n) + k^(2^n) is prime.
-- The problem: that least k exists for every positive index n (the sequence is total).
-- The first five terms a(1) = ... = a(5) = 1 give the five known Fermat primes;
-- a(6) = 8 because (8+1)^32 + 8^32 is prime and (k+1)^32 + k^32 is composite for k < 8.

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, Nat.Prime ((k + 1) ^ (2 ^ n) + k ^ (2 ^ n)) := by
  sorry

end OMA.S_oeis_a080208

