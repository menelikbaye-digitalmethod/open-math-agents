import Mathlib

/-!
# A245094: Total squares count in n-th generation of Pythagoras tree variation which is rhombitrihexagonal tiling.

Source: https://oeis.org/A245094
Credit: @ivillar

Status: open conjecture (Colin Barker, Nov 12 2014)

The sequence is due to Kival Ngaokrajang (Nov 12 2014); offset 0, data 1, 2, 4, 8, 13, 20, 24,
27, 33, 36, 42, ...

Conjectures from Colin Barker, Nov 12 2014, in the formula section of A245094:
(1) a(n) = 3*((-1)^n + 6*n-5)/4 for n > 5.
(2) a(n) = a(n-1) + a(n-2) - a(n-3) for n > 8.
(3) G.f.: (2*x^8 - 4*x^7 - x^6 + 3*x^5 + 3*x^4 + 3*x^3 + x^2 + x + 1) / ((x-1)^2*(x+1)).
And, in the same section: "It follows from the above conjecture that this sequence consists of
interlaced polynomials for n > 5: a(2n) = 3*(3n-1) and a(2n+1) = 9*n." - Avi Friedlich, May 09
2015.
(The comment of Wolfdieter Lang on the limit tessellation (3,4,6,4) is a geometric claim about
the figure, not about the counts, and is not part of this statement.)

Formalization notes:
* The terms of the entry were computed by its PARI program (by the author of the sequence), and
  `a` follows that program: a(0..6) = 1, 2, 4, 8, 13, 20, 24 and, for n ≥ 7, a(n) = a(n-1) + 3
  for odd n and a(n-1) + 6 for even n. This reproduces all 61 terms of the data (n = 0..60).
* (1) is stated in ℚ for every n > 5; (2) in ℤ for every n > 8; (3) is the g.f.
  Sum_{n>=0} a(n) x^n, stated with the denominator cleared as an identity of formal power series
  over ℤ (the denominator has constant coefficient 1); Friedlich's interlaced polynomials are
  stated for all indices 2m, 2m+1 > 5, i.e. for m ≥ 3. `main` is the conjunction.
-/

namespace OMA.S_oeis_a245094

open PowerSeries

/-- A245094(n), following the entry's PARI program. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 13
  | 5 => 20
  | 6 => 24
  | n + 7 => a (n + 6) + (if (n + 7) % 2 = 1 then 3 else 6)

/-- Barker's conjectures and Friedlich's interlaced polynomials for A245094. -/
theorem main :
    (∀ n : ℕ, 5 < n → (a n : ℚ) = 3 * ((-1) ^ n + 6 * n - 5) / 4) ∧
    (∀ n : ℕ, 8 < n → (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3)) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 2 * (X + 1)) =
      2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + 3 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 3 + X ^ 2 + X + 1 ∧
    (∀ m : ℕ, 3 ≤ m → a (2 * m) = 3 * (3 * m - 1) ∧ a (2 * m + 1) = 9 * m) := by
  sorry

end OMA.S_oeis_a245094
