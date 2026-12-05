import Mathlib

/-!
# OEIS A307535: smallest k with 2^(2^n) + k*2^n + 1 prime

Source: https://oeis.org/A307535

Credit: @max-otc

Claim: for all n > 4, 2^(2^n) + a(n)*2^n + 1 = A307532(n), where A307532(n) is the smallest k > 2^(2^n)+1 with 2^(k-1) ≡ 1 (mod (2^(2^n)-1)*k).
Conventions: both sequences have offset 0, and n ranges over all naturals with n > 4.
-/

namespace OMA.S_oeis_a307535

/-- A307535: smallest k ≥ 0 such that 2^(2^n) + k*2^n + 1 is prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | Nat.Prime (2 ^ (2 ^ n) + k * 2 ^ n + 1)}

/-- A307532: smallest k > 2^(2^n)+1 with 2^(k-1) ≡ 1 (mod (2^(2^n)-1)*k). -/
noncomputable def b (n : ℕ) : ℕ :=
  sInf {k : ℕ | 2 ^ (2 ^ n) + 1 < k ∧
    2 ^ (k - 1) ≡ 1 [MOD (2 ^ (2 ^ n) - 1) * k]}

theorem main : ∀ n : ℕ, 4 < n → 2 ^ (2 ^ n) + a n * 2 ^ n + 1 = b n := by
  sorry

end OMA.S_oeis_a307535
