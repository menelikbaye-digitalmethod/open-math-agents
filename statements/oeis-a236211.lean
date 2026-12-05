import Mathlib

/-!
# OEIS A236211: Bennett's conjecture on a^x - b^y = c having at most one solution

Source: https://oeis.org/A236211
Credit: Sudharsan Rajendiran

A236211 lists the numbers `c > 0` for which there exist integers `a > 1` and `b > 1` such that the
equation `a^x - b^y = c` has two solutions in positive integers `x, y`. Bennett proved that there
are always at most two solutions, and conjectured that if `a, b, c` are positive integers with
`a > 1` and `b > 1`, then `a^x - b^y = c` has at most one solution in positive integers `x, y`,
except for the triples `(a,b,c) = (3,2,1), (2,5,3), (6,2,4), (2,3,5), (15,6,9), (13,3,10),
(2,3,13), (91,2,89), (280,5,275), (6,3,1215), (4930,30,4900)`. As noted in the entry (Lingling
Tong, Jun 2026), Bennett actually listed 11 exceptional equations, which also yield the triples
`(4,3,13), (16,3,13), (6,9,1215), (6,81,1215)` (for instance `16 - 3 = 16^2 - 3^5 = 13` and
`4^2 - 3 = 4^4 - 3^5 = 13`). We state Bennett's conjecture with all
15 exceptional triples; a brute-force search with `a, b <= 5000` (resp. `b <= 100` for `a > 100`)
and powers below `10^13` finds exactly these 15 triples.

Conventions: the equation is read in `ℤ`; at most one solution means any two solutions
`(x, y)`, `(x', y')` with positive exponents coincide.
-/

namespace OMA.S_oeis_a236211

/-- The 15 exceptional triples `(a, b, c)`. -/
def exceptions : Finset (ℕ × ℕ × ℕ) :=
  {(3, 2, 1), (2, 5, 3), (6, 2, 4), (2, 3, 5), (15, 6, 9), (13, 3, 10), (2, 3, 13), (91, 2, 89),
    (280, 5, 275), (6, 3, 1215), (4930, 30, 4900), (4, 3, 13), (16, 3, 13), (6, 9, 1215),
    (6, 81, 1215)}

theorem main : ∀ a b c : ℕ, 1 < a → 1 < b → 0 < c → (a, b, c) ∉ exceptions →
    ∀ x y x' y' : ℕ, 0 < x → 0 < y → 0 < x' → 0 < y' →
      (a : ℤ) ^ x - (b : ℤ) ^ y = c → (a : ℤ) ^ x' - (b : ℤ) ^ y' = c → x = x' ∧ y = y' := by
  sorry

end OMA.S_oeis_a236211
