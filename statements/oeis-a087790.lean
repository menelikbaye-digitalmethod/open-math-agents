import Mathlib

/-!
# OEIS A087790: partial sums of A085068

Source: https://oeis.org/A087790
Credit: @max-otc

Claim: a(n) = 3n + O(sqrt(n)), where a(n) = sum_{k=0}^{n} A085068(k).
A085068(n) is the number of steps k >= 1 of the map x -> (4/3)*ceiling(x), started at n,
needed to reach an integer, or -1 if no integer is ever reached.
Offset 0; the iteration is done in the rationals. The claim is stated as an IsBigO as n -> infinity.
-/

namespace OMA.S_oeis_a087790

/-- The map x -> (4/3) * ceiling x on the rationals. -/
def step (x : ℚ) : ℚ := 4 / 3 * (⌈x⌉ : ℚ)

/-- A085068: least k >= 1 with step^[k] n an integer, or -1 if there is none. -/
noncomputable def b (n : ℕ) : ℤ :=
  open Classical in
  if h : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, step^[k] (n : ℚ) = (m : ℚ) then
    ((Nat.find h : ℕ) : ℤ)
  else -1

/-- A087790: partial sums of A085068, offset 0. -/
noncomputable def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), b k

theorem main :
    (fun n : ℕ => ((a n : ℝ) - 3 * (n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ)) := by
  sorry

end OMA.S_oeis_a087790
