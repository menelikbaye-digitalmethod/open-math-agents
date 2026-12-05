import Mathlib

/-!
# A084950: Array of coefficients of denominator polynomials of the n-th approximation of the continued fraction x/(1+x/(2+x/(3+..., related to Laguerre polynomial coefficients.

Source: https://oeis.org/A084950
Credit: @xor2k

Wouter Meeussen (Aug 08 2010), in the comment section of A084950:
  Conjecture: also coefficient triangle of the denominators of the (n-th convergents to) the
  continued fraction w/(1+w/(2+w/(3+w/... This continued fraction converges to
  0.697774657964... = BesselI(1,2)/BesselI(0,2) for w=1. For instance, the denominator of
  w/(1 + w/(2 + w/(3 + w/(4 + w/5)))) equals 120 + 96*w + 9*w^2.

All three sentences of the comment are stated, as one conjunction. (W. Lang's later comments in
the entry call the first sentence the first part of W. Meeussen's conjecture, so the Bessel
sentence is read as its second part.)

Conventions and reading choices (REVIEW FLAGS):
* The triangle. The present NAME of the entry is the continued-fraction description itself (the
  name was changed after the conjecture was settled), so it cannot serve as the independent
  definition. The triangle is defined by the formula W. Meeussen gave on the same day in the
  formula section, a(n, m) = ((n-m)!/m!)*binomial(n-m,m), n >= 0, 0 <= m <= floor(n/2) (his second
  Mathematica program, announced as equivalent to the continued-fraction program). `T n m` is this
  number; the natural-number division (n-m)!/m! is exact because m <= n-m. `T n m` is set to 0
  for 2*m > n (outside the triangle). `a k` is the triangle read by rows (row n has
  floor(n/2)+1 entries), offset 0, only used for the comparison with DATA.
* Denominators of the convergents. The continued fraction is b0 + a1/(b1 + a2/(b2 + ...)) with
  b0 = 0, b_k = k and a_k = w for k >= 1. Its n-th convergent is A_n/B_n with the standard
  recurrence A_n = b_n*A_(n-1) + a_n*A_(n-2), B_n = b_n*B_(n-1) + a_n*B_(n-2) and the standard
  initial values A_(-1) = 1, A_0 = b0 = 0, B_(-1) = 0, B_0 = 1, as polynomials in w = X over the
  integers (this is the recurrence q(n,x) = n*q(n-1,x) + x*q(n-2,x) with the inputs given in
  W. Lang's comment). In Lean the index is shifted by one: `A k` is A_(k-1), `B k` is B_(k-1),
  and `P n = A (n+1)`, `Q n = B (n+1)` are numerator and denominator of the n-th convergent,
  n >= 0. The denominator is this B_n; it is not reduced. Lowest terms do not matter: the
  determinant formula gives P_n*Q_(n-1) - P_(n-1)*Q_n = (-1)^(n-1)*w^n, so a common factor of P_n
  and Q_n divides w^n, and Q_n has constant term n! which is not 0, so P_n/Q_n is already in
  lowest terms (this remark is not part of the Lean statement).
* First sentence: Q_n = sum of T(n,m)*X^m over 0 <= m <= floor(n/2), for every n >= 0, an identity
  in the polynomial ring over the integers (so the coefficients above floor(n/2) vanish).
* Second sentence: for w = 1 the convergents P_n(1)/Q_n(1) (real numbers) tend to
  BesselI(1,2)/BesselI(0,2), and this number lies strictly between 0.697774657964 and
  0.697774657965. The modified Bessel function at 2 is defined by its power series
  I_v(z) = sum over k >= 0 of (z/2)^(2k+v)/(k!*(k+v)!) at z = 2, integer order v >= 0:
  `besselI2 v` is the sum of 1/(k!*(k+v)!).
* Third sentence: the convergent w/(1 + w/(2 + w/(3 + w/(4 + w/5)))) is the 5th one, so the
  instance is Q 5 = 120 + 96*X + 9*X^2.

Numerical check: a Python copy of the definitions gives for `a` the terms 1, 1, 2, 1, 6, 4, 24, 18,
1, 120, 96, 9, 720, 600, 72, 1, 5040, 4320, 600, 16, 40320, 35280, ...; compared with DATA:
identical for all 49 terms of the entry. The coefficients of Q_n from the recurrence agree with
T(n,m) for all n < 40, and P_11(1)/Q_11(1) = 57999271/83120346 = 0.69777465796400...
-/

namespace OMA.S_oeis_a084950

open Polynomial Filter Topology

/-- Meeussen's formula a(n, m) = ((n-m)!/m!)*binomial(n-m,m) for 0 ≤ m ≤ n/2, and 0 outside. -/
def T (n m : ℕ) : ℕ :=
  if 2 * m ≤ n then (n - m).factorial / m.factorial * (n - m).choose m else 0

/-- A084950 (offset 0): the triangle read by rows, row n = T(n,0), ..., T(n, floor(n/2)). -/
def a (k : ℕ) : ℕ :=
  ((List.range (k + 1)).flatMap fun n => (List.range (n / 2 + 1)).map (T n)).getD k 0

/-- Numerators of the convergents, index shifted by one: `A k` is A_(k-1). -/
noncomputable def A : ℕ → ℤ[X]
  | 0 => 1
  | 1 => 0
  | (k + 2) => C ((k + 1 : ℕ) : ℤ) * A (k + 1) + X * A k

/-- Denominators of the convergents, index shifted by one: `B k` is B_(k-1). -/
noncomputable def B : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | (k + 2) => C ((k + 1 : ℕ) : ℤ) * B (k + 1) + X * B k

/-- Numerator of the n-th convergent of w/(1+w/(2+w/(3+..., w = X. -/
noncomputable def P (n : ℕ) : ℤ[X] := A (n + 1)

/-- Denominator of the n-th convergent of w/(1+w/(2+w/(3+..., w = X. -/
noncomputable def Q (n : ℕ) : ℤ[X] := B (n + 1)

/-- BesselI(v, 2) for an integer order v ≥ 0, by its power series. -/
noncomputable def besselI2 (v : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / ((k.factorial : ℝ) * ((k + v).factorial : ℝ))

/-- Meeussen's conjecture: the triangle gives the denominators of the convergents; for w = 1 the
continued fraction converges to BesselI(1,2)/BesselI(0,2) = 0.697774657964...; the instance n = 5. -/
theorem main :
    (∀ n : ℕ, Q n = ∑ m ∈ Finset.range (n / 2 + 1), C (T n m : ℤ) * X ^ m) ∧
    Tendsto (fun n : ℕ => (((P n).eval 1 : ℤ) : ℝ) / (((Q n).eval 1 : ℤ) : ℝ)) atTop
      (𝓝 (besselI2 1 / besselI2 0)) ∧
    ((0.697774657964 : ℝ) < besselI2 1 / besselI2 0 ∧
      besselI2 1 / besselI2 0 < (0.697774657965 : ℝ)) ∧
    Q 5 = 120 + 96 * X + 9 * X ^ 2 := by
  sorry

end OMA.S_oeis_a084950
