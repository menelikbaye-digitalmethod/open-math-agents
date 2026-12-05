import Mathlib

/-!
# OEIS A058953: k = p*2^x with tau(k) - m = A058933(k), m in {0,1}

Source: https://oeis.org/A058953

Credit: @max-otc

Claim: for every k = p*2^x (p prime, x ≥ 0) in the sequence, i.e. with tau(k) = A058933(k) + m for some m ∈ {0,1}, we have p = 2 → m = 1, and for p > 2, m = 0 iff p is in A040069 (x^3 = 15 has a solution mod p).
Conventions: A058933(n) is the number of j in [1, n] with the same number of prime factors (with multiplicity) as n. The m is determined by k.
-/

namespace OMA.S_oeis_a058953

/-- A058933: number of j ≤ n with bigomega j = bigomega n. -/
def a058933 (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun j => (Nat.primeFactorsList j).length = (Nat.primeFactorsList n).length)).card

theorem main : ∀ (p x m : ℕ), p.Prime → m ≤ 1 →
    (p * 2 ^ x).divisors.card = a058933 (p * 2 ^ x) + m →
    (p = 2 → m = 1) ∧ (p ≠ 2 → (m = 0 ↔ ∃ y : ZMod p, y ^ 3 = 15)) := by
  sorry

end OMA.S_oeis_a058953
