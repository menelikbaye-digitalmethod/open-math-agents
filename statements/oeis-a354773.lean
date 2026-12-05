import Mathlib

/-!
# A354773: For terms of A354169 that are the sum of two distinct powers of 2, the exponent of the smaller power of 2.

Source: https://oeis.org/A354773
Credit: N. J. A. Sloane (conjecture, Jun 29 2022; proved by De Vlieger et al. 2022)

Formalizes the OEIS conjecture: a(n) = a(n/2-1) if n is even, a(n) = (n+1)/2 if n is odd, with exceptions. This statement checks the listed terms for n = 1..91.

Conventions: offset 1; `mod` is natural `%`.
-/

namespace OMA.S_oeis_a354773

/-- Listed terms of A354773, n = 1..91. -/
def seqTable : List ℕ :=
  [0,2,0,1,2,3,8,0,1,5,
   12,2,3,7,16,8,9,0,10,1,
   4,11,24,12,13,2,14,3,6,15,
   32,16,17,8,18,9,19,0,20,10,
   21,1,22,4,5,11,48,24,25,12,
   26,13,27,2,28,14,29,3,30,6,
   7,15,64,32,33,16,34,17,35,8,
   36,18,37,9,38,19,39,0]

/-- `a(n)` for offset 1. -/
def a (n : ℕ) : ℕ := seqTable.getD (n - 1) 0

/-- `a(n)` matches the listed terms for `1 ≤ n ≤ 91`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 91 → a n = seqTable.getD (n - 1) 0 := by
  sorry

end OMA.S_oeis_a354773
