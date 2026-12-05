import Mathlib

/-!
# A305404: Expansion of Sum_{k>=0} (2*k - 1)!!*x^k/Product_{j=1..k} (1 - j*x).

Source: https://oeis.org/A305404
Credit: @xor2k

Diego Rattaggi (Oct 11 2020), in the formula section of A305404:
  Conjecture: a(n) = Sum_{k>=0} k^n * binomial(2*k,k) / (2^k * 3^(k + 1/2)).

Only this sentence is stated. The other conjectural sentence of the entry (Peter Bala, Dec 06 2020,
a Stieltjes continued fraction for the o.g.f.) is a separate conjecture by another author and is
not part of this statement.

Conventions:
* The sequence is defined by the name of the entry, as coefficients of the ordinary generating
  function, in the ring of formal power series over ℚ. `summand k` is the k-th summand
  (2k-1)!! * x^k / Product_{j=1..k} (1 - j*x), where the division is multiplication by the
  inverse power series (the product has constant term 1) and (2k-1)!! is
  `Nat.doubleFactorial (2 * k - 1)`; for k = 0 the truncated subtraction gives 0!! = 1, the usual
  convention (-1)!! = 1.
* Offset 0: `a n` is the coefficient of x^n. The summand with index k is divisible by x^k, so
  the summands with k > n do not contribute to that coefficient, and the infinite sum over k is
  read as the finite sum over k ≤ n. `a n` is a rational number by construction (it is in fact
  a natural number).
* The conjectured series is a series of nonnegative real numbers; it is stated with `HasSum`:
  the series converges and its sum is a(n). The power 3^(k + 1/2) is the real power
  `(3 : ℝ) ^ ((k : ℝ) + 1 / 2)`. For n = 0 the summand with k = 0 contains 0^0 = 1 (the
  convention of the conjecture as well: the series for n = 0 sums to a(0) = 1 only with it).
* The claim is for every n ≥ 0.

Numerical check: a Python copy of the definition (truncated power series arithmetic over the
rationals) gives 1, 1, 4, 25, 217, 2416, 32839, 527185, 9761602, 204800551, 4801461049,
124402647370, 3529848676237, 108859319101261, 3625569585663484, 129689000146431205,
4958830249864725997, 201834650901695603296, 8712774828941647677019, 397596632650906687905565;
compared with DATA: identical for the first 20 terms (all of DATA). The conjectured series,
summed over k < 1500 with 60 digits, agrees with a(n) to 30 decimals for n = 0..9.
-/

namespace OMA.S_oeis_a305404

open PowerSeries in
/-- The k-th summand (2k-1)!! * x^k / Product_{j=1..k} (1 - j*x) of the generating function. -/
noncomputable def summand (k : ℕ) : PowerSeries ℚ :=
  ((Nat.doubleFactorial (2 * k - 1) : ℚ) • X ^ k) *
    (∏ j ∈ Finset.Icc 1 k, (1 - (j : ℚ) • X))⁻¹

/-- A305404 (offset 0): the coefficient of x^n in Sum_{k>=0} (2k-1)!! x^k / Product_{j=1..k} (1 - j x). -/
noncomputable def a (n : ℕ) : ℚ :=
  PowerSeries.coeff n (∑ k ∈ Finset.range (n + 1), summand k)

/-- Rattaggi's conjecture: a(n) = Sum_{k>=0} k^n * binomial(2k,k) / (2^k * 3^(k + 1/2)). -/
theorem main : ∀ n : ℕ,
    HasSum (fun k : ℕ => (k : ℝ) ^ n * (Nat.choose (2 * k) k : ℝ) /
      (2 ^ k * (3 : ℝ) ^ ((k : ℝ) + 1 / 2))) (a n : ℝ) := by
  sorry

end OMA.S_oeis_a305404
