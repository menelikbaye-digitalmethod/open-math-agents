import Mathlib

/-!
# OEIS A060322: Collatz (3x+1)/2 stopping times

Source: https://oeis.org/A060322
Credit: @max-otc

Claim: a(n) counts the integers x ≥ 1 whose stopping time is n, for the map x -> x/2 (x even), x -> (3x+1)/2 (x odd). The conjecture is that a(n) / a(n-1) tends to 4/3, which is how 'lim a(n) = a(n-1)*4/3' is read here.
Conventions: offset 1. The stopping time of 1 is 1 (as in the OEIS data), so the stopping time is the number of steps to first reach 1, plus 1. Hence a(n) counts x with exactly n-1 steps. Such x satisfy x ≤ 2^(n-1), because each reverse step either doubles or divides by 3.
The conjecture is stated as Tendsto (a(n+1)/a(n)) atTop (nhds (4/3)) over ℝ, for n ≥ 1.
Not stated here: nothing else.
-/

namespace OMA.S_oeis_a060322

/-- One step of the Collatz map: x/2 if x is even, (3x+1)/2 if x is odd. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- a(n) for n ≥ 1: number of x ≥ 1 reaching 1 for the first time after exactly n-1 steps
(stopping time n with the stopping time of 1 equal to 1). -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 ^ (n - 1))).filter
    (fun x => T^[n - 1] x = 1 ∧ ∀ k < n - 1, T^[k] x ≠ 1)).card

theorem main : Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop (nhds (4 / 3)) := by
  sorry

end OMA.S_oeis_a060322
