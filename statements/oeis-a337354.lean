import Mathlib

/-!
# A337354: a(n) is the numerator of Product_{i=0..n-1} (n-i)^((-1)^ceiling(i/2)).

Source: https://oeis.org/A337354
Credit: @xor2k

Formalizes the OEIS A337354 conjecture (Andrew Howroyd, Aug 25 2020), in the formula section:
  Conjecture: a(4*n)/A337355(4*n) ~ 0.5990701173677... (=A076390).

Conventions:
* Offset 1. `f n` is the rational number Product_{i=0..n-1} (n-i)^((-1)^ceiling(i/2)) of the name,
  i.e. (n/(n-1)) * ((n-3)/(n-2)) * ((n-4)/(n-5)) * ... (the comment of the entry); the exponent
  (-1)^ceiling(i/2) is the integer 1 or -1, and the power is the integer power in `ℚ`
  (all bases n-i are positive, so no division by zero occurs).
* `a n` (A337354) is the numerator `Rat.num` and `A337355 n` the denominator `Rat.den` of the
  reduced fraction `f n`, by the definitions of the two entries (A337355: denominator of the same
  product). Hence a(4n)/A337355(4n) is the fraction `f (4n)` itself.
* A076390 is the decimal expansion of the lemniscate constant B; the formula section of A076390
  gives the closed form `(2*Pi)^(-1/2)*GAMMA(3/4)^2`, which is used here as the constant
  (0.59907011736779...).
* The symbol `~` (asymptotic to a nonzero constant) is stated as convergence of the sequence
  a(4n)/A337355(4n) to this constant as n tends to infinity, which is equivalent to the quotient
  of the two sides tending to 1.
* The sentence is about the indices 4n only; nothing about other residues is claimed in the entry.

Numerical check: a Python copy of the definition gives
a(1..20) = 1, 2, 3, 2, 5, 9, 7, 40, 45, 7, 308, 48, 975, 539, 88, 1664, 1105, 24255, 13376, 56576 and
A337355(1..20) = 1, 1, 2, 3, 6, 5, 5, 63, 56, 4, 225, 77, 1232, 312, 65, 2695, 1408, 14144, 9945, 92169;
compared with DATA: identical for the first 40 terms of both A337354 and A337355. The fraction
f(4n) is 0.5998... at n = 100 and 0.5990705 at n = 200000, the constant is 0.5990701173677...
-/

namespace OMA.S_oeis_a337354

/-- The fraction Product_{i=0..n-1} (n-i)^((-1)^ceiling(i/2)). -/
def f (n : ℕ) : ℚ :=
  ∏ i ∈ Finset.range n, ((n : ℚ) - (i : ℚ)) ^ ((-1 : ℤ) ^ ⌈(i : ℚ) / 2⌉₊)

/-- A337354 (offset 1): the numerator of `f n`. -/
def a (n : ℕ) : ℤ := (f n).num

/-- A337355 (offset 1): the denominator of `f n`. -/
def A337355 (n : ℕ) : ℕ := (f n).den

/-- Howroyd's conjecture: a(4n)/A337355(4n) tends to the lemniscate constant B
= (2*Pi)^(-1/2)*Gamma(3/4)^2 (A076390). -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a (4 * n) : ℝ) / (A337355 (4 * n) : ℝ)) Filter.atTop
      (nhds ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (3 / 4) ^ 2)) := by
  sorry

end OMA.S_oeis_a337354
