import Mathlib

/-!
# OEIS A316189: sum of reciprocals of twin m^2+1 primes

Source: https://oeis.org/A316189
Credit: @max-otc

Claim: the series over all twin pairs (m^2+1, (m+2)^2+1) of primes, summing 1/(m^2+1) + 1/((m+2)^2+1), converges, and its value is 0.357745147...
Conventions: pairs are indexed by m with m^2+1 and (m+2)^2+1 both prime, counted with multiplicity (so 17 appears in the pairs m=2 and m=4, as in the OEIS formula).
'0.357745147...' is read as the sum lying in [0.357745147, 0.357745148).
Not stated here: the remark that a(9) = 1 is probable, and the approximation (2*log(7/3)/log(17))^2.
-/

namespace OMA.S_oeis_a316189

/-- Term attached to m: 1/(m^2+1) + 1/((m+2)^2+1) if both m^2+1 and (m+2)^2+1 are prime, else 0. -/
noncomputable def term (m : ℕ) : ℝ :=
  if Nat.Prime (m ^ 2 + 1) ∧ Nat.Prime ((m + 2) ^ 2 + 1) then
    1 / ((m : ℝ) ^ 2 + 1) + 1 / (((m : ℝ) + 2) ^ 2 + 1)
  else 0

theorem main : Summable term ∧ (357745147 / 1000000000 : ℝ) ≤ ∑' m, term m ∧
    ∑' m, term m < (357745148 / 1000000000 : ℝ) := by
  sorry

end OMA.S_oeis_a316189
