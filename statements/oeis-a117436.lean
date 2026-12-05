import Mathlib

/-!
# A117436: Triangle related to exp(x)*sec(2*x).

Source: https://oeis.org/A117436
Author of the entry: Paul Barry, Mar 16 2006.

Data (rows n = 0..6, offset 0): 1; 0, 1; 4, 0, 1; 0, 12, 0, 1; 80, 0, 24, 0, 1;
0, 400, 0, 40, 0, 1; 3904, 0, 1200, 0, 60, 0, 1; ...

Conjecture (from the entry): "Conjecture: The d-th diagonal (starting with d=0) is
proportional to the sequence of generalized binomial coefficients binomial(-x, d) where x is
the column index. - Søren G. Have, Feb 26 2017"

Formalization notes.
* Definition, from the formula section: the triangle whose k-th column has e.g.f.
  (x^k/k!)*sec(2*x). So `T n k = n! * [x^n] (x^k/k!) * sec(2x)`, where `sec2` is the power
  series inverse of `cos(2x)` over ℚ (`PowerSeries.cos ℚ` rescaled by 2). The entries
  vanish for k > n, outside the triangle.
* The d-th diagonal (d = 0 is the main diagonal of 1's) is the sequence T(k+d, k), k >= 0,
  whose k-th entry lies in the k-th column of the triangle.
* `gbinom z d = z (z-1) ... (z-d+1) / d!` is the generalized binomial coefficient
  binomial(z, d).
* Column index. With columns numbered from 0 the claim fails at once (for d = 2 the column 0
  entry is T(2,0) = 4 while binomial(0, 2) = 0), so the column index x of the entry
  T(k+d, k) is counted from 1: x = k + 1, i.e. the first column of the triangle is
  column 1. This is the reading under which the entry's data agree with the comment.
* "Proportional": for each d there is one rational constant c with T(k+d, k) =
  c * binomial(-(k+1), d) for every k >= 0.
-/

namespace OMA.S_oeis_a117436

open PowerSeries

/-- The power series sec(2x) = 1 / cos(2x) over ℚ. -/
noncomputable def sec2 : PowerSeries ℚ := (rescale (2 : ℚ) (cos ℚ))⁻¹

/-- A117436: T(n, k) = n! [x^n] (x^k/k!) sec(2x). -/
noncomputable def T (n k : ℕ) : ℚ :=
  (n.factorial : ℚ) * coeff n ((1 / (k.factorial : ℚ)) • (X ^ k * sec2))

/-- The generalized binomial coefficient binomial(z, d) = z (z-1) ... (z-d+1) / d!. -/
def gbinom (z : ℚ) (d : ℕ) : ℚ := (∏ i ∈ Finset.range d, (z - i)) / (d.factorial : ℚ)

theorem main : ∀ d : ℕ, ∃ c : ℚ, ∀ k : ℕ, T (k + d) k = c * gbinom (-((k : ℚ) + 1)) d := by
  sorry

end OMA.S_oeis_a117436
