import Mathlib

/-!
# Rassias's conjecture (OEIS A277878)

Source: https://oeis.org/A277878
Credit: @max-otc

Claim: for every odd prime p (that is, p = prime(n) with n ≥ 2, the OEIS offset), there exist primes q and r with q > r such that p = (q + r + 1)/r.
Convention: the division is exact, so it is written as p * r = q + r + 1 in ℕ. The condition q > r is taken from the OEIS title. The prime p = 2 is excluded, matching offset 2.
-/

namespace OMA.S_oeis_a277878

/-- Rassias's conjecture: every odd prime p admits primes r < q with p * r = q + r + 1. -/
theorem main : ∀ p : ℕ, p.Prime → 3 ≤ p →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ r < q ∧ p * r = q + r + 1 := by
  sorry

end OMA.S_oeis_a277878
