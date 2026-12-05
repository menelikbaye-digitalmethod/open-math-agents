import Mathlib

/-!
# A261954: Start with a single equilateral triangle for n=0; for the odd n-th generation add a triangle at each expandable side of the triangles of the (n-1)-th generation (this is the "side to side" version); for the even n-th generation use the "side to vertex" version; a(n) is the number of triangles added in the n-th generation.

Source: https://oeis.org/A261954
Credit: @Mapika (AI-assisted: Claude Code, model claude-opus-5-5).

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

## The conjecture

OEIS A261954, offset 0, FORMULA lines (Colin Barker, Sep 10 2015):

> Conjectures from Colin Barker, Sep 10 2015: (Start)
> a(n) = a(n-2)+a(n-4)-a(n-6) for n>6.
> G.f.: (7*x^6+6*x^5+8*x^4+3*x^3+2*x^2+3*x+1) / ((x-1)^2*(x+1)^2*(x^2+1)).
> (End)

## Modelling choices

* The sequence is defined in the NAME line by a geometric growth process. It is modelled here
  by the explicit description given in the entry's own FORMULA line:
  `a(0) = 1, a(1) = 3; for even n >= 2, a(n) = 9*(n/2-1) + 3 or a(n) = A017197(n/2-1); for odd
  n >= 3, a(n) = a(n-2) + 9, if mod(n,4) = 1 otherwise a(n) = a(n-2) + 3.`
  This definition reproduces the DATA line (`1, 3, 3, 6, 12, 15, 21, 18, 30, 27, 39, 30, ...`).
  So the statement is Barker's conjecture for the sequence as described by that formula line;
  it does not re-derive the formula from the geometric process.
* The g.f. is stated as an identity of formal power series over `ℚ` for `Sum_{n>=0} a(n) x^n`,
  multiplied out by the denominator `(x-1)^2*(x+1)^2*(x^2+1)`.
* The recurrence is stated in `ℤ` (it has a minus sign) for every `n > 6`, as in the source.
-/

namespace OMA.S_oeis_a261954

open PowerSeries

/-- A261954 as described by the FORMULA line of the entry: `a(0) = 1`, `a(1) = 3`; for even
`n >= 2`, `a(n) = 9*(n/2-1) + 3`; for odd `n >= 3`, `a(n) = a(n-2) + 9` if `n ≡ 1 (mod 4)` and
`a(n) = a(n-2) + 3` otherwise. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n + 2 =>
    if (n + 2) % 2 = 0 then 9 * ((n + 2) / 2 - 1) + 3
    else if (n + 2) % 4 = 1 then a n + 9 else a n + 3

/-- Barker's conjectured g.f. and recurrence for A261954. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℚ)) *
        ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1)) =
      7 * X ^ 6 + 6 * X ^ 5 + 8 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 ∧
    ∀ n : ℕ, 6 < n → (a n : ℤ) = a (n - 2) + a (n - 4) - a (n - 6) := by
  sorry

end OMA.S_oeis_a261954
