import Mathlib

/-!
# A358268: least k > 0 with binary weight of k^n equal to n times binary weight of k

Source: https://oeis.org/A358268
Credit: @max-otc

Conjecture: a(n) tends to infinity as n tends to infinity, where a(n) is the least k > 0 such that
the binary weight of k^n equals n times the binary weight of k (offset 1).
Conventions: binary weight is the sum of the binary digits; a is defined via sInf, so a(0) is
irrelevant to the limit (the OEIS offset is 1).
-/

namespace OMA.S_oeis_a358268

/-- Binary weight (number of 1s in the binary expansion). -/
def binWeight (m : ℕ) : ℕ := (Nat.digits 2 m).sum

/-- a(n) is the least k > 0 with binWeight (k^n) = n * binWeight k. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ binWeight (k ^ n) = n * binWeight k}

theorem main : Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a358268
