import Mathlib

/-!
# A160693: Numerator of the 2n-th raw moment for distribution of distances between two points picked at random in the interior of a unit cube.

Source: https://oeis.org/A160693
Credit: @xor2k

Jérôme Houdayer (Nov 23 2016), in the formula section of A160693:
  Conjecture: a(n)/A160694(n) = n!*Sum_{i=0..n,j=0..n-i} 1/((i+1)!(j+1)!(n-i-j+1)!(2i+1)(2j+1)(2(n-i-j)+1)).

This is the only conjecture of the entry and it is stated completely, for every n ≥ 0 (offset 0).

Conventions:
* The 2n-th raw moment of the distance D between two independent uniform points
  (x1, x2, x3), (y1, y2, y3) of the unit cube is E[D^(2n)], the integral over [0,1]^6 of
  ((x1-y1)^2 + (x2-y2)^2 + (x3-y3)^2)^n. `moment n` is this real number, written as an
  iterated integral over the six coordinates, each over the interval 0..1 (the integrand is a
  polynomial, so the iterated integral is the integral over the cube; the boundary has measure 0,
  so interior or closed cube makes no difference).
* A160693(n) and A160694(n) are by their names the numerator and the denominator of this
  moment (A160694: Denominator of the 2n-th raw moment for distribution of distances between
  two points picked at random in the interior of a unit cube), in lowest terms. So the
  statement says: the moment is a rational number q, and its numerator q.num = a(n) and
  denominator q.den = A160694(n) satisfy a(n)/A160694(n) = the conjectured sum, an identity in ℚ.
  The sequences are defined by the names of the entries (the moment), not by the Mathematica
  programs and not by the conjectured sum.

Numerical check: exact polynomial integration in Python of the six-fold integral gives the
moments 1, 1/2, 11/30, 211/630, 187/525, 5899/13860, 3524083/6306300 for n = 0..6 (direct
expansion in six variables) and, using only the independence of the three coordinates, for
n = 0..20; compared with DATA: numerators identical for all 21 terms of A160693
(1, 1, 11, 211, 187, 5899, 3524083, 28603, 13845523, 35907769, 61759507, 19402663051, ...),
denominators identical for the first 22 terms of A160694
(1, 2, 30, 630, 525, 13860, 6306300, 36036, 11486475, 18517590, 18828810, 3346393050, ...).
-/

namespace OMA.S_oeis_a160693

/-- The 2n-th raw moment of the distance between two random points of the unit cube. -/
noncomputable def moment (n : ℕ) : ℝ :=
  ∫ x1 in (0 : ℝ)..1, ∫ y1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, ∫ y2 in (0 : ℝ)..1,
    ∫ x3 in (0 : ℝ)..1, ∫ y3 in (0 : ℝ)..1,
      ((x1 - y1) ^ 2 + (x2 - y2) ^ 2 + (x3 - y3) ^ 2) ^ n

/-- Houdayer's conjecture: the moment is the rational number q with numerator a(n) = q.num and
denominator A160694(n) = q.den, and a(n)/A160694(n) equals the sum. -/
theorem main : ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) = moment n ∧
    (q.num : ℚ) / (q.den : ℚ) = (n.factorial : ℚ) *
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        1 / (((i + 1).factorial : ℚ) * ((j + 1).factorial : ℚ) * ((n - i - j + 1).factorial : ℚ)
          * (2 * (i : ℚ) + 1) * (2 * (j : ℚ) + 1) * (2 * ((n - i - j : ℕ) : ℚ) + 1)) := by
  sorry

end OMA.S_oeis_a160693
