import Mathlib

/-!
# Largest quadratic nonresidues at consecutive primes
Sources: https://oeis.org/A088199 and https://oeis.org/A088196
Credit: @rgoldman73-dev (Codex).

The largest quadratic nonresidue is the maximum of the nonsquares in
{0,...,p-1}. The default zero for an empty set is irrelevant for odd primes.
We quantify over consecutive odd primes q < p, exactly the successive
terms of A088196 (whose first term is at prime 3). Nonpositive first
difference means largestNonresidue p <= largestNonresidue q.
The source program's initial comparison at prime 3 uses a sentinel 1;
its value is 2 and hence does not contribute a member of A088199.
-/

namespace OMA.S_oeis_a088199

noncomputable def largestNonresidue (p : ℕ) : ℕ := by
  classical
  exact ((Finset.range p).filter (fun a : ℕ => ¬ IsSquare (a : ZMod p))).sup id

theorem main : ∀ q p : ℕ, q.Prime → p.Prime → 3 ≤ q → q < p →
    (∀ r : ℕ, q < r → r < p → ¬ r.Prime) →
    largestNonresidue p ≤ largestNonresidue q → p % 8 = 1 := by
  sorry

end OMA.S_oeis_a088199
