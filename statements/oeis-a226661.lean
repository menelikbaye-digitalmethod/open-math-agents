import Mathlib

/-!
# OEIS A226661: a(n) > 0 for all n

Source: https://oeis.org/A226661
Credit: @max-otc

Claim: for every n ≥ 1 there is a positive (odd) k and a primitive cycle of positive integers
under the 3x+k map T_k with exactly n odd elements. This is equivalent to a(n) > 0 for all n ≥ 1.
Conventions: T_k(x) = x/2 for even x and (3x+k)/2 for odd x, with k odd. The cycle is the orbit of a
periodic point x > 0, and its odd elements are counted over one minimal period.
Primitive is formalised as: the gcd of the cycle elements is 1. This is my reading of the OEIS
wording, since a cycle that is a common multiple of another cycle has a common divisor greater than 1.
Not stated here: the OEIS data values themselves.
-/

namespace OMA.S_oeis_a226661

/-- The 3x+k map on naturals. -/
def T (k x : ℕ) : ℕ := if Even x then x / 2 else (3 * x + k) / 2

/-- Number of odd elements in the cycle through x. -/
noncomputable def oddCount (k x : ℕ) : ℕ :=
  ((Finset.range (Function.minimalPeriod (T k) x)).filter (fun i => Odd ((T k)^[i] x))).card

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 0 < k ∧ Odd k ∧ ∃ x : ℕ, 0 < x ∧
    x ∈ Function.periodicPts (T k) ∧
    (∀ d : ℕ, (∀ i : ℕ, d ∣ (T k)^[i] x) → d = 1) ∧
    oddCount k x = n := by
  sorry

end OMA.S_oeis_a226661
