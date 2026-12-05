import Mathlib

/-!
# Plouffe's conjectured generating function for OEIS A003237 (partially achiral planted trees)

Source: https://oeis.org/A003237
Credit: @kristianstoyl

A003237 (offset 0): "Number of partially achiral planted trees with n nodes", data
0, 0, 1, 1, 2, 3, 6, 10, 19, 33, 62, 110, 204, 366, 677, 1223, ...

The conjecture is the one recorded (and rejected) in the entry's comment:
"The g.f. z*(1-z**2-z**3-z**4+z**5)/(1-z-2*z**2+3*z**5) conjectured by Simon Plouffe in his
1992 dissertation is wrong."
`main` below states Plouffe's conjecture; according to the comment it is false.

Definition used. The entry gives the generating function
"G.f.: A(x) = x*G(x)/(x-G(x)), where G(x) = G000081(x^2), G000081(x) = x+x^2+2*x^3+ ... being
the g.f. for A000081."
* `r = A000081` (rooted trees) is defined by its standard recurrence (the one used by the Maple
  and Mathematica programs of the entry): `r 0 = 0`, `r 1 = 1`,
  `r (n+1) = (1/n) * Sum_{k=1..n} (Sum_{d | k} d * r d) * r (n-k+1)`; `rtList n` is the list
  `[r 0, ..., r n]`.
* `g n` is the coefficient of `x^n` in `G(x) = G000081(x^2)`.
* `A = x*G/(x - G)` means `x*A = x*G + G*A`; comparing coefficients of `x^(n+1)` (and using
  `g 0 = g 1 = 0`) gives `a(n) = g(n) + Sum_{j=1..n} g(j+1) * a(n-j)`, which is the recursion
  used for `aList n = [a 0, ..., a n]`.
Check (`#eval`): `r` gives 0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842 and `a` reproduces all
39 terms of the DATA section.

Reading (index alignment). Plouffe's series is z + z^2 + 2 z^3 + 3 z^4 + 6 z^5 + 10 z^6 + ...,
so it lists the sequence from its first nonzero term with exponent 1 (the numbering of the
1973 Handbook / M0766), whereas the entry now has offset 0 with a(2) = 1. The coefficient of
`z^n` in Plouffe's series therefore corresponds to `a(n+1)`, and `main` says that the generating
function of `n ↦ a(n+1)` equals Plouffe's rational function, written without division as
`(Sum a(n+1) z^n) * (1 - z - 2 z^2 + 3 z^5) = z * (1 - z^2 - z^3 - z^4 + z^5)` in `ℤ⟦X⟧`.
With this alignment the two sides agree in the coefficients of `z^0, ..., z^11`. (Without the
shift the claim would already fail at `z^1`, since `a(1) = 0`.)
-/

namespace OMA.S_oeis_a003237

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

/-- Coefficient of `x^n` in `G(x) = G000081(x^2)`. -/
def g (n : ℕ) : ℕ := if n % 2 = 0 then r (n / 2) else 0

/-- `aList n = [a 0, ..., a n]` with `a(n) = g(n) + Sum_{j=1..n} g(j+1) * a(n-j)`,
i.e. `A(x) = x*G(x)/(x - G(x))`. -/
def aList : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let L := aList n
    L ++ [g (n + 1) + ∑ j ∈ Finset.Icc 1 (n + 1), g (j + 1) * L.getD (n + 1 - j) 0]

/-- A003237 (offset 0). -/
def a (n : ℕ) : ℕ := (aList n).getD n 0

/-- Plouffe's conjectured g.f. `z*(1-z^2-z^3-z^4+z^5)/(1-z-2*z^2+3*z^5)` for the sequence
`a(1), a(2), a(3), ...`. -/
theorem main :
    (PowerSeries.mk fun n => (a (n + 1) : ℤ)) * (1 - X - 2 * X ^ 2 + 3 * X ^ 5) =
      X * (1 - X ^ 2 - X ^ 3 - X ^ 4 + X ^ 5) := by
  sorry

end OMA.S_oeis_a003237
