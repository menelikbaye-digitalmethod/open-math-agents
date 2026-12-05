import Mathlib

/-!
# OEIS A350400: least k with A350399(k) = n

Source: https://oeis.org/A350400
Credit: @max-otc

A350399(k) counts prime pairs (p,q) with p ≤ q, p+q = 2k and p*q mod 2k prime (k ≥ 1).
A350400(n), for n ≥ 0, is the least k ≥ 1 with A350399(k) = n, or 0 if there is none.
Conjecture: A350400(n) > 0 for all n, i.e. every n ≥ 0 occurs as a value of A350399.
Conventions: a(n) is sInf of the set of such k, which is 0 when the set is empty.
Since p ≤ q and p+q = 2k, p ranges over 0..k and q = 2k - p, with no truncation issue.
-/

namespace OMA.S_oeis_a350400

/-- A350399: number of prime pairs (p,q), p ≤ q, p+q = 2k, with p*q mod 2k prime. -/
def b (k : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter
    (fun p => p.Prime ∧ (2 * k - p).Prime ∧ (p * (2 * k - p) % (2 * k)).Prime)).card

/-- A350400: least k ≥ 1 with b k = n, or 0 if there is none. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ b k = n}

theorem main : ∀ n : ℕ, 0 < a n := by
  sorry

end OMA.S_oeis_a350400
