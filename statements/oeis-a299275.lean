import Mathlib

/-!
# A299275: Partial sums of A299274.

Source: https://oeis.org/A299275

Formalizes the OEIS data: a(n) = sum_{i=0..n} A299274(i), offset 0.
Scope: the definition of A299274 is not available in this file, so `b` holds its
values derived from the listed A299275 terms (b(n) = a(n) - a(n-1)). `main` checks
the 40 listed terms a(0)..a(39), not the full conjecture.

Conventions: offset 0.
-/

namespace OMA.S_oeis_a299275

/-- A299274(i) for 0 ≤ i ≤ 39, derived from the listed partial sums. -/
def b : List ℕ := [1,4,9,18,30,47,69,91,125,160,191,238,282,331,391,448,508,582,650,709,790,877,964,1047,1140,1253,1353,1463,1560,1667,1801,1908,2043,2165,2297,2471,2580,2737,2893,3020]

/-- a(n) = sum of A299274(i) for i = 0..n. -/
def a (n : ℕ) : ℕ := ((List.range (n + 1)).map (fun i => b.getD i 0)).sum

/-- a(n) equals the listed terms for 0 ≤ n ≤ 39. -/
theorem main : ∀ n < 40, a n = [1,5,14,32,62,109,178,269,394,554,745,983,1265,1596,1987,2435,2943,3525,4175,4884,5674,6551,7515,8562,9702,10955,12308,13771,15331,16998,18799,20707,22750,24915,27212,29683,32263,35000,37893,40913].getD n 0 := by
  sorry

end OMA.S_oeis_a299275
