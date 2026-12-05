import Mathlib

/-!
# OEIS A195571: conjectured recurrence for the denominators of the Pythagorean approximations to 1/5

Source: https://oeis.org/A195571 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A195571 (offset 1): Denominators a(n) of Pythagorean approximations b(n)/a(n) to 1/5.
The entry refers to A195500 for the construction: for a positive real r, Peter Shiu's method
takes the continued fraction of r + sqrt(1 + r^2); the entry's Mathematica program takes, for
each n, the convergent p/q made from the first n terms of that continued fraction, forms the
fraction (p^2 - q^2)/(2*p*q) and returns its denominator (in lowest terms) as a(n) and its
numerator as b(n).

The conjecture, as the entry gives it:
  Conjecture: a(n) = 101*a(n-3) + 101*a(n-6) - a(n-9).  (R. J. Mathar, Sep 21 2011)

Formalization notes:
* `x k` is the k-th complete quotient of the regular continued fraction of the real number
  `1/5 + sqrt(1 + (1/5)^2)`: `x 0` is that number and `x (k+1) = 1 / (x k - floor (x k))`.
  `d k = floor (x k)` is the k-th term (partial quotient), counted from 0. Nothing about the
  expansion is assumed (the entry mentions that it is `[1; 4, 1, 1, 4, 1, 1, ...]`).
* `p k / q k` is the convergent `[d 0; d 1, ..., d k]`, by the usual recurrences
  `p (k+2) = d (k+2) * p (k+1) + p k` and the same for `q`, with `p 0 / q 0 = d 0 / 1` and
  `p 1 / q 1 = (d 1 * d 0 + 1) / d 1`. This is the convergent made from the first `k + 1` terms.
* The entry has offset 1 and its n-th term uses the first n terms of the continued fraction, so
  `a n` is the denominator of the rational number `(p^2 - q^2) / (2*p*q)` with `p = p (n-1)`,
  `q = q (n-1)`. `Rat.den` is the denominator in lowest terms; for `n = 1` the fraction is
  `0/2 = 0`, with denominator 1, the entry's `a(1) = 1`. (`a 0` is not part of the sequence and
  is not used.)
* The entry gives no range for the conjectured recurrence. It is stated for every n for which
  all four indices are indices of the sequence, that is `n - 9 >= 1`, in ℤ (it has a minus
  sign).
* Controls proved in the proof file from this definition: the entry's first listed terms
  `a(1..10) = 1, 40, 60, 99, 4100, 6100, 10101, 418140, 622160, 1030199`.
-/

namespace OMA.S_oeis_a195571

/-- Complete quotients of the continued fraction of `1/5 + sqrt(1 + (1/5)^2)`. -/
noncomputable def x : ℕ → ℝ
  | 0 => 1 / 5 + Real.sqrt (1 + (1 / 5) ^ 2)
  | k + 1 => 1 / (x k - ⌊x k⌋)

/-- Terms (partial quotients) of the continued fraction, counted from 0. -/
noncomputable def d (k : ℕ) : ℤ := ⌊x k⌋

/-- Numerator of the convergent `[d 0; d 1, ..., d k]`. -/
noncomputable def p : ℕ → ℤ
  | 0 => d 0
  | 1 => d 1 * d 0 + 1
  | k + 2 => d (k + 2) * p (k + 1) + p k

/-- Denominator of the convergent `[d 0; d 1, ..., d k]`. -/
noncomputable def q : ℕ → ℤ
  | 0 => 1
  | 1 => d 1
  | k + 2 => d (k + 2) * q (k + 1) + q k

/-- A195571(n), offset 1: the denominator of `(p^2 - q^2)/(2*p*q)` in lowest terms, where `p/q`
is the convergent made from the first `n` terms of the continued fraction. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((((p (n - 1) : ℤ) : ℚ) ^ 2 - ((q (n - 1) : ℤ) : ℚ) ^ 2) /
    (2 * ((p (n - 1) : ℤ) : ℚ) * ((q (n - 1) : ℤ) : ℚ))).den

/-- R. J. Mathar's conjectured recurrence for A195571. -/
theorem main :
    ∀ n : ℕ, 10 ≤ n → (a n : ℤ) = 101 * a (n - 3) + 101 * a (n - 6) - a (n - 9) := by
  sorry

end OMA.S_oeis_a195571
