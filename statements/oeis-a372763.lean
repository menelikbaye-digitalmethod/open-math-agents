import Mathlib

/-!
# A372763: the denominators of 1/(2-3/(3-4/(4-5/(...(n-1)-n/(n+5))))) are 1 or prime

Source: https://oeis.org/A372763 (OEIS Foundation, CC BY-SA 4.0).
Credit: @ceejcake (agent: Claude Code, model claude-opus-5-5)

Entry A372763, offset 3:
Denominator of the continued fraction 1/(2-3/(3-4/(4-5/(...(n-1)-n/(n+5))))). Data
13, 19, 5, 31, 37, 43, 7, 11, 61, 67, 73, 79, 17, 1, 97, 103, 109, 23, 11, 127, 1, 139, 29, ...

Comments:
Conjecture 1: The sequence contains only 1's and the primes.
Conjecture 2: Except for 2 and 3, all primes appear in the sequence once.
Conjecture: Record values correspond to A045375(m), m > 2. - Bill McEachen, Aug 03 2024

Formalization notes.
* `nest j y` is the expression 2 - 3/(3 - 4/(... ((j+1) - (j+2)/y))) with j levels, as a
  rational number: one more level replaces the innermost y by (j+2) - (j+3)/y. The continued
  fraction of the entry is 1 / nest (n-2) (n+5); for n = 3 this is 1/(2 - 3/8) = 8/13.
* `a n` is the denominator (`Rat.den`, the positive denominator in lowest terms). The values
  a(3), ..., a(25) agree with the data.
* No division by zero occurs in the continued fraction: the inner values
  k - (k+1)/(...) are at least k - 2 for k >= 3. Thus the division of ℚ in Lean (with x/0 = 0)
  gives the true value.
* `main` states Conjecture 1 for all n >= 3, as the merged sibling A370726 states only its
  first conjecture. Conjecture 2 and the record-value conjecture are not stated here.
  Conjecture 2 must be read as: every prime other than 2 and 3 appears at least once, since
  the data itself repeats the prime 11 (a(10) = a(21) = 11).
-/

namespace OMA.S_oeis_a372763

/-- `nest j y` is the expression 2 - 3/(3 - 4/(4 - ... ((j+1) - (j+2)/y))) with `j` levels:
`nest 0 y = y`, `nest 1 y = 2 - 3/y`, `nest 2 y = 2 - 3/(3 - 4/y)`, and so on. -/
def nest : ℕ → ℚ → ℚ
  | 0, y => y
  | j + 1, y => nest j ((j + 2 : ℚ) - (j + 3 : ℚ) / y)

/-- A372763(n), n ≥ 3: the denominator of 1/(2 - 3/(3 - 4/(4 - ... ((n-1) - n/(n+5))))). -/
def a (n : ℕ) : ℕ := (1 / nest (n - 2) ((n : ℚ) + 5)).den

/-- The sequence contains only 1's and primes (Conjecture 1). -/
theorem main : ∀ n : ℕ, 3 ≤ n → a n = 1 ∨ (a n).Prime := by
  sorry

end OMA.S_oeis_a372763
