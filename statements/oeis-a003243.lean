import Mathlib

/-!
# Plouffe's conjectured generating function for OEIS A003243 (partially achiral trees)

Source: https://oeis.org/A003243

A003243 (offset 1): Number of partially achiral trees with n nodes. Data
1, 1, 1, 2, 3, 6, 9, 19, 30, 61, 99, 198, 333, 650, 1115, 2143, ...

The conjecture is the one recorded (and rejected) in the entry's comment:
The g.f. (1-z**2-2*z**3-8*z**4+7*z**5+4*z**6)/(1-z-z**2-2*z**3-6*z**4+14*z**5) was conjectured
by Simon Plouffe in his 1992 dissertation, but this is incorrect.
`main` below states Plouffe's conjecture; according to the comment it is false.

Definition used. The entry's PARI program (Herman Jamke) computes the sequence (after
Harary and Robinson) from
* T(x) = Sum_{k>=1} A000081(k) x^k, the g.f. of rooted trees, and G(x) = T(x^2);
* P(x) = x*G(x)/(x - G(x)), the g.f. of partially achiral planted trees A003237;
* A(x) = G(x)*(x + P(x) + (P(x)^2 - P(x^2))/(2*x))/x^2 - (P(x)^2 + P(x^2))/(2*x^2) + G(x),
and the coefficient of x^n in A(x) is a(n). The definitions below compute these coefficients:
* `r = A000081`, `g` (coefficients of G) and `p = A003237` (coefficients of P, offset 0) are
  defined exactly as in the merged statement of the sibling A003237: `r` by the standard
  recurrence `r (n+1) = (1/n) * Sum_{k=1..n} (Sum_{d | k} d * r d) * r (n-k+1)`, and `p` from
  `x*P = x*G + G*P`, i.e. `p(n) = g(n) + Sum_{j=1..n} g(j+1) * p(n-j)`.
* `psq n` and `ev n` are the coefficients of x^n in P(x)^2 and in P(x^2).
* `hc n` is the coefficient of x^n in x + P(x) + (P(x)^2 - P(x^2))/(2*x), i.e.
  `[n = 1] + p(n) + (psq(n+1) - ev(n+1))/2`.
* `a n` is the coefficient of x^n in A(x), i.e.
  `Sum_{i=0..n} g(i+2) * hc(n-i) - (psq(n+2) + ev(n+2))/2 + g(n)`.
The divisions by 2 are exact (psq(m) - ev(m) and psq(m) + ev(m) are even) and psq(m) is at least
ev(m), so the natural number operations in `hc` and `a` are the rational ones.
Check (`#eval`): `a 0 = 0`, and `a 1, ..., a 36` are the 36 terms of the DATA section.

Reading (index alignment). Plouffe's series is 1 + z + z^2 + 2 z^3 + 3 z^4 + 6 z^5 + ..., so it
lists the sequence from a(1) with exponent 0. The coefficient of `z^n` in Plouffe's series
therefore corresponds to `a(n+1)`, and `main` says that the generating function of
`n ↦ a(n+1)` equals Plouffe's rational function, written without division as
`(Sum a(n+1) z^n) * (1-z-z^2-2z^3-6z^4+14z^5) = 1-z^2-2z^3-8z^4+7z^5+4z^6` in `ℤ⟦X⟧`.
With this alignment the two sides agree in the coefficients of `z^0, ..., z^10`. (With the
offset-free alignment `Sum a(n) z^n` the claim would already fail at `z^0`, since `a 0 = 0`.)
-/

namespace OMA.S_oeis_a003243

open PowerSeries

/-- `rtList n = [r 0, r 1, ..., r n]` for `r = A000081`:
`r (n+1) = (1/n) * Sum_{k=1..n} (Sum_{d | k} d * r d) * r (n-k+1)` for `n ≥ 1`. -/
def rtList : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let L := rtList n
    L ++ [if n = 0 then 1
          else (∑ k ∈ Finset.Icc 1 n, (∑ d ∈ k.divisors, d * L.getD d 0) * L.getD (n - k + 1) 0) / n]

/-- A000081: number of rooted trees with `n` nodes. -/
def r (n : ℕ) : ℕ := (rtList n).getD n 0

/-- Coefficient of `x^n` in `G(x) = T(x^2)`. -/
def g (n : ℕ) : ℕ := if n % 2 = 0 then r (n / 2) else 0

/-- `pList n = [p 0, ..., p n]` with `p(n) = g(n) + Sum_{j=1..n} g(j+1) * p(n-j)`,
i.e. `P(x) = x*G(x)/(x - G(x))`. -/
def pList : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let L := pList n
    L ++ [g (n + 1) + ∑ j ∈ Finset.Icc 1 (n + 1), g (j + 1) * L.getD (n + 1 - j) 0]

/-- A003237 (offset 0): partially achiral planted trees, the coefficients of `P(x)`. -/
def p (n : ℕ) : ℕ := (pList n).getD n 0

/-- Coefficient of `x^n` in `P(x)^2`. -/
def psq (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), p i * p (n - i)

/-- Coefficient of `x^n` in `P(x^2)`. -/
def ev (n : ℕ) : ℕ := if n % 2 = 0 then p (n / 2) else 0

/-- Coefficient of `x^n` in `x + P(x) + (P(x)^2 - P(x^2))/(2*x)`. -/
def hc (n : ℕ) : ℕ := (if n = 1 then 1 else 0) + p n + (psq (n + 1) - ev (n + 1)) / 2

/-- A003243 (offset 1): the coefficient of `x^n` in
`G(x)*(x + P(x) + (P(x)^2 - P(x^2))/(2*x))/x^2 - (P(x)^2 + P(x^2))/(2*x^2) + G(x)`. -/
def a (n : ℕ) : ℤ :=
  ((∑ i ∈ Finset.range (n + 1), g (i + 2) * hc (n - i) : ℕ) : ℤ)
    - ((psq (n + 2) + ev (n + 2)) / 2 : ℕ) + (g n : ℤ)

/-- Plouffe's conjectured g.f. `(1-z^2-2*z^3-8*z^4+7*z^5+4*z^6)/(1-z-z^2-2*z^3-6*z^4+14*z^5)`
for the sequence `a(1), a(2), a(3), ...`. -/
theorem main :
    (PowerSeries.mk fun n => a (n + 1)) * (1 - X - X ^ 2 - 2 * X ^ 3 - 6 * X ^ 4 + 14 * X ^ 5) =
      1 - X ^ 2 - 2 * X ^ 3 - 8 * X ^ 4 + 7 * X ^ 5 + 4 * X ^ 6 := by
  sorry

end OMA.S_oeis_a003243
