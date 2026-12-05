import Mathlib

/-!
# OEIS A351627: a(n) = A133411(n+1)/A133411(n), conjecture that all terms are prime

Source: https://oeis.org/A351627
Credit: @max-otc

Claim: every term a(n) (n ≥ 1) of A351627 is a prime number.
Conventions: A133411 has offset 1 with A133411(1) = 1 and A133411(n) is the smallest highly
composite number that is a multiple of A133411(n-1) and larger than it. Here `hcnSeq` is
0-indexed (`hcnSeq 0` = A133411(1)), so `hcnSeq (n-1)` = A133411(n). Then
a(n) = hcnSeq n / hcnSeq (n-1) for n ≥ 1.
Highly composite: positive and has strictly more divisors than every smaller positive integer.
-/

namespace OMA.S_oeis_a351627

/-- `m` is a highly composite number. -/
def IsHCN (m : ℕ) : Prop :=
  0 < m ∧ ∀ k, k < m → 0 < k → k.divisors.card < m.divisors.card

/-- A133411, 0-indexed: `hcnSeq 0 = 1`, then the smallest highly composite number
that is a proper multiple of the previous term. -/
noncomputable def hcnSeq : ℕ → ℕ
  | 0 => 1
  | n + 1 => sInf {m : ℕ | IsHCN m ∧ hcnSeq n ∣ m ∧ hcnSeq n < m}

/-- A351627 with offset 1: a(n) = A133411(n+1) / A133411(n). -/
noncomputable def a (n : ℕ) : ℕ := hcnSeq n / hcnSeq (n - 1)

/-- All terms of A351627 (n ≥ 1) are prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → Nat.Prime (a n) := by
  sorry

end OMA.S_oeis_a351627
