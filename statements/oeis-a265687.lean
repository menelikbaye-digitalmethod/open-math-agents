import Mathlib

/-!
# OEIS A265687: the '3x+1' trajectory polygon lying above the chord

Source: https://oeis.org/A265687
Credit: @max-otc

Conjecture: the set of numbers k such that the polygon formed by the 3x+1 trajectory of k and the chord from (0,k) to (r,1) lies strictly above that chord is finite.
Conventions: k ≥ 3, because k = 1 has r = 0 and k = 2 has no interior points, and neither appears in the data. The trajectory must reach 1, and r is the first index with T^r k = 1. The condition is T^i k > k + i(1-k)/r for 0 < i < r, cleared of denominators in ℤ.
Not stated here: nothing; the OEIS data and the divisibility remarks (3 or 7 mod 8, above 10^8) are comments, not part of the conjecture.
-/

namespace OMA.S_oeis_a265687

/-- The 3x+1 map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Number of iterations of T needed to reach 1 (0 if never reached). -/
noncomputable def steps (k : ℕ) : ℕ := sInf {i : ℕ | T^[i] k = 1}

/-- k is in the sequence: k ≥ 3, the trajectory reaches 1, and every interior trajectory point
lies strictly above the line through (0,k) and (r,1), i.e. T^i k * r > k * r + i * (1 - k). -/
def P (k : ℕ) : Prop :=
  3 ≤ k ∧ (∃ i : ℕ, T^[i] k = 1) ∧
    ∀ i : ℕ, 0 < i → i < steps k →
      ((T^[i] k : ℕ) : ℤ) * (steps k : ℤ) > (k : ℤ) * (steps k : ℤ) + (i : ℤ) * (1 - (k : ℤ))

theorem main : {k : ℕ | P k}.Finite := by
  sorry

end OMA.S_oeis_a265687
