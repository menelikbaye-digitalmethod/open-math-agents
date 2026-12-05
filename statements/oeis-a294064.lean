import Mathlib

/-!
# OEIS A294064: the reciprocals of k with 2k ± 3 and 3k ± 2 all prime have a finite sum

Source: https://oeis.org/A294064 (OEIS Foundation, CC BY-SA 4.0).

Entry: numbers k such that 2*k - 3, 2*k + 3, 3*k - 2, 3*k + 2 are primes (offset 1, data
5, 7, 13, 35, 43, 55, 77, 127, ...).

Conjecture (from the entry): the sum over n ≥ 1 of 1/a(n) = 0.57... converges.

Formalization notes:
* For k ≥ 2 the subtractions are exact; for k = 1, 2*k - 3 truncates to 0 in ℕ, which is not
  prime, matching -1 not being prime.
* Convergence of the series is stated as summability of 1/k over the set of terms; the
  numerical value 0.57... is not part of the claim.
-/

namespace OMA.S_oeis_a294064

/-- `k` is a term of A294064. -/
def IsTerm (k : ℕ) : Prop :=
  (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (3 * k - 2).Prime ∧ (3 * k + 2).Prime

/-- The sum of the reciprocals of the terms converges. -/
theorem main : Summable (fun k : {k : ℕ // IsTerm k} => (1 : ℝ) / (k : ℕ)) := by
  sorry

end OMA.S_oeis_a294064
