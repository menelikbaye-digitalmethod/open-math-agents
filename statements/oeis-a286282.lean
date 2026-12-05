import Mathlib

/-!
# A286282: Ken Knowlton's elevator (version 2), Mathar's two recurrences

Title (OEIS): "Stage at which Ken Knowlton's elevator (version 2) reaches floor n for the
first time."
Source: https://oeis.org/A286282

Conjectures quoted from the entry (both by R. J. Mathar, May 21 2017):
"Conjecture: a(n) +(-n-2)*a(n-1) +3*(n-1)*a(n-2) +(-3*n+8)*a(n-3) +(n-4)*a(n-4)=0."
"Conjecture: (n+1)*a(n) +(-n^2+3*n-27)*a(n-1) +3*(-n^2+10*n-13)*a(n-2)
 +(n-3)*(4*n-17)*a(n-3)=0."

Definitions and conventions.
* The entry records a theorem of R. L. Graham (May 10 2017), "Let b(n) = Sum_{k=0..n} n!/k!
  = A000522(n). Then a(n) = 2*b(n-1)-n+2-2*(n-1)!", restated in the FORMULA section as
  "a(n) = 2*A002627(n-1) - (n-2)" (N. J. A. Sloane, May 15 2017) and used by the Maple
  program of the entry. The terms beyond a(13) in the DATA section were computed from it.
  We use this formula as the definition of `a`; the elevator process itself is NOT
  formalised here.
* `c` is A002627, by its defining recurrence "a(n) = n*a(n-1) + 1, a(0) = 0":
  0, 1, 3, 10, 41, 206, ...
* Offset 1 as in the OEIS; `a 0` is never used. Each recurrence is stated for all n for
  which every index is at least 1: n >= 5 for the first, n >= 4 for the second. They are
  identities between integers, so `a` takes values in `ℤ`; the subtractions `n - i` in the
  indices are exact in those ranges.
* Checked against the OEIS data: `a 1, ..., a 23` evaluate to
  1, 2, 5, 18, 79, 408, 2469, 17314, 138555, 1247052, 12470593, ...,
  3862700051430010560949, all 23 terms of the DATA section.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a286282

/-- A002627: `c 0 = 0`, `c n = n * c (n-1) + 1`. -/
def c : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) * c n + 1

/-- A286282 (offset 1) through the formula `a(n) = 2*A002627(n-1) - (n-2)`. -/
def a (n : ℕ) : ℤ := 2 * (c (n - 1) : ℤ) - ((n : ℤ) - 2)

theorem main :
    (∀ n : ℕ, 5 ≤ n →
      a n + (-(n : ℤ) - 2) * a (n - 1) + 3 * ((n : ℤ) - 1) * a (n - 2)
        + (-3 * (n : ℤ) + 8) * a (n - 3) + ((n : ℤ) - 4) * a (n - 4) = 0) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℤ) + 1) * a n + (-(n : ℤ) ^ 2 + 3 * (n : ℤ) - 27) * a (n - 1)
        + 3 * (-(n : ℤ) ^ 2 + 10 * (n : ℤ) - 13) * a (n - 2)
        + ((n : ℤ) - 3) * (4 * (n : ℤ) - 17) * a (n - 3) = 0) := by
  sorry

end OMA.S_oeis_a286282
