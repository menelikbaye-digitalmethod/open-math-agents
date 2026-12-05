import Mathlib

/-!
# OEIS A358617: zeros among the first n terms of row n of the Gilbreath array

Source: https://oeis.org/A358617

Credit: @max-otc

Claim: with S = (a(n)/n), liminf S > 2/5 and limsup S < 3/5.
Conventions: the array of A036262 has row 0 = the primes 2,3,5,... and each next row is the absolute differences of consecutive terms of the previous row. The OEIS data (a(2)=0, a(3)=1) shows that 'row n' with offset 1 means row n-1 in this 0-indexed array. a(n) counts zeros among the first n terms (columns 0..n-1) of that row, for n ≥ 1.
-/

namespace OMA.S_oeis_a358617

/-- Gilbreath array: `gil k j` is entry `j` of row `k` (both 0-indexed); row 0 is the primes. -/
noncomputable def gil : ℕ → ℕ → ℕ
  | 0, j => Nat.nth Nat.Prime j
  | k + 1, j => Int.natAbs ((gil k (j + 1) : ℤ) - (gil k j : ℤ))

/-- A358617: number of zeros among the first n terms of row n (1-indexed, i.e. row n-1) of the array. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => gil (n - 1) j = 0)).card

theorem main :
    (2 / 5 : ℝ) < Filter.liminf (fun n : ℕ => (a n : ℝ) / n) Filter.atTop ∧
    Filter.limsup (fun n : ℕ => (a n : ℝ) / n) Filter.atTop < (3 / 5 : ℝ) := by
  sorry

end OMA.S_oeis_a358617
