import Mathlib

/-!
# OEIS A145040: Mersenne prime exponents p with 2^p - 1 congruent to 31 mod 5!

Source: https://oeis.org/A145040
Credit: Sudharsan Rajendiran

A145040 lists the primes `p` such that `2^p - 1` is prime and `2^p - 1 ≡ 31 (mod 5!)`, i.e. mod 120.
Jinyuan Wang conjectured (Nov 24 2019): for `n > 1`, the Mersenne number `M(n) = 2^n - 1` is in this
sequence iff `5^M(n-1) ≡ 1 (mod M(n))`.

Conventions: the sequence lists exponents, so we read the phrase that `M(n)` is in this sequence as
the exponent `n` being a term, i.e. `n` prime, `2^n - 1` prime and `2^n - 1 ≡ 31 (mod 120)`; this is
the reading of Wang's accompanying comment, which shows `5^(2^(a(k)-1) - 1) ≡ 1 (mod 2^a(k) - 1)` for
every term `a(k)`. With it the equivalence holds for all `2 ≤ n < 2300` (checked numerically).
-/

namespace OMA.S_oeis_a145040

/-- Membership in A145040: `p` is prime, `2^p - 1` is prime and `2^p - 1 ≡ 31 (mod 5!)`. -/
def InSeq (p : ℕ) : Prop :=
  p.Prime ∧ (2 ^ p - 1).Prime ∧ (2 ^ p - 1) % Nat.factorial 5 = 31

/-- The Mersenne number `M(n) = 2^n - 1`. -/
def M (n : ℕ) : ℕ := 2 ^ n - 1

theorem main : ∀ n : ℕ, 1 < n → (InSeq n ↔ 5 ^ M (n - 1) ≡ 1 [MOD M n]) := by
  sorry

end OMA.S_oeis_a145040
