import Mathlib

/-!
# OEIS A307873: infinitely many -1 terms

Source: https://oeis.org/A307873
Credit: @max-otc

Claim: there are infinitely many n for which a(n) = -1, that is, for p = prime(n) the number p R_k p (decimal concatenation) is composite for every k ≥ 1.
Conventions: offset 1, so prime(1) = 2, and k ranges over k ≥ 1. R_k = (10^k - 1)/9 is the k-th repunit. Concatenation is computed arithmetically using the digit count of p.
The sequence a is not defined separately; a(n) = -1 is expressed as 'no k ≥ 1 gives a prime'.
-/

namespace OMA.S_oeis_a307873

/-- The k-th repunit (1 repeated k times). -/
def repunit (k : ℕ) : ℕ := (10 ^ k - 1) / 9

/-- Decimal concatenation of p, R_k, p. -/
def cat (p k : ℕ) : ℕ :=
  let d := (Nat.digits 10 p).length
  p * 10 ^ (k + d) + repunit k * 10 ^ d + p

theorem main :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ ∀ k : ℕ, 1 ≤ k → ¬ Nat.Prime (cat (Nat.nth Nat.Prime (n - 1)) k)} := by
  sorry

end OMA.S_oeis_a307873
