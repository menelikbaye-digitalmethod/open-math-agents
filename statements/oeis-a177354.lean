import Mathlib

/-!
# A177354: moments of the density 24*x^4*exp(-x)/((x^4*exp(-x)*Ei(x) - x^3 - x^2 - 2*x - 6)^2 + Pi^2*x^8*exp(-2*x))

Source: https://oeis.org/A177354
Entry by Groux Roland, Dec 10 2010.

Conjecture (from the entry, %F line):
"a(n) = 5*A111532(n+1) (conjecture). - R. J. Mathar, Dec 14 2010"

Formalization notes.
* Offset 0, as in the entry. The entry gives the sequence by the recurrence
  "a(n) = (1/24)*( (n+6)! - 5*(n+5)! - Sum_{i=0..n-1} (n+4-i)!*a(i) )"
  (the case k = 4 of the family a(n,k) of its %C line, which is how the moments are
  computed there; the PARI program uses the same recurrence, with a(0) = 5, which is also
  the value of the formula at n = 0). We define `a` by this recurrence over `ℚ`; the
  natural number subtraction `n + 4 - i` with `i < n` never truncates.
* A111532 is row 5 of the square table A111528, whose entries are given in A111528 by
  "T(n, 0) = 1, T(0, k) = k!, otherwise for n>=1 and k>=1:
   T(n, k) = (T(n-1, k+1) - T(n-1, k))/n - Sum_{j=1..k-1} T(n, j)*T(n-1, k-j)".
  `T n` is row n as a function of k; `nextRow n r` computes row n+1 from row n = `r`
  (for k = k' + 1 the sum over `j : Fin k'` is the sum over j' = j + 1 from 1 to k' = k - 1).
  Rows are indexed from 0 (row 0 is the factorials), and A111532(n) = T(5, n), with
  offset 0 (1, 1, 7, 61, 619, ...).
* Division is exact in both recurrences, so working in `ℚ` changes nothing.
-/

namespace OMA.S_oeis_a177354

/-- Row n+1 of A111528, computed from row n given as `r`. -/
def nextRow (n : ℕ) (r : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => (r (k + 2) - r (k + 1)) / (n + 1) - ∑ j : Fin k, nextRow n r (j + 1) * r (k - j)
decreasing_by have := j.isLt; omega

/-- The table A111528: `T n k` is the entry in row n, column k. -/
def T : ℕ → ℕ → ℚ
  | 0 => fun k => (k.factorial : ℚ)
  | n + 1 => nextRow n (T n)

/-- A111532(n): row 5 of A111528. -/
def A111532 (n : ℕ) : ℚ := T 5 n

/-- A177354(n), by the recurrence of the entry. -/
def a (n : ℕ) : ℚ :=
  (((n + 6).factorial : ℚ) - 5 * (n + 5).factorial
    - ∑ i : Fin n, ((n + 4 - i).factorial : ℚ) * a i) / 24
decreasing_by exact i.isLt

theorem main : ∀ n : ℕ, a n = 5 * A111532 (n + 1) := by
  sorry

end OMA.S_oeis_a177354
