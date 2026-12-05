import Mathlib

/-!
# A253895: Total number of octagons in two variants of an octagon expansion after n iterations: either "side-to-side" or "vertex-to-vertex", respectively.

Source: https://oeis.org/A253895
Credit: @ivillar

Status: open conjecture (Colin Barker, Jan 17 2015)

The sequence is due to Kival Ngaokrajang (Jan 17 2015); offset 1, data 1, 3, 7, 14, 25, 41, 63,
90, 120, 154, 192, 233, ...

Conjectures from Colin Barker, Jan 17 2015, in the formula section of A253895:
a(n) = (-4-i*(-i)^n+i*i^n-18*n+8*n^2)/4 for n>8, where i=sqrt(-1).
G.f.: -x*(x^12-2*x^10-x^8+2*x^6+2*x^5+2*x^4+x^3+2*x^2+1) / ((x-1)^3*(x^2+1)).

Formalization notes:
* The terms of the entry were computed by its PARI program (by the author of the sequence), and
  `a` follows that program: an increment `d n` (n - 1 for 2 ≤ n ≤ 7; 5, 3, 4 for n = 8, 9, 10;
  and for n ≥ 11 periodic in n mod 4: 3, 4, 5, 4 for n ≡ 0, 1, 2, 3), a running sum
  `b n = 1 + d 2 + ... + d n` (the program's variable a), and a(n) = b 1 + ... + b n (the
  program's variable p). This reproduces all 51 terms of the data (n = 1..51). `a 0 = 0` and
  `b 0 = 0` are placeholders for the term the entry does not have; `a 0 = 0` is also the
  coefficient of x^0 of the g.f.
* The closed form is stated in `ℂ` for every n > 8, with i = `Complex.I`.
* The g.f. is Sum_{n>=1} a(n) x^n, stated as an identity of formal power series over `ℤ` with
  the denominator cleared (the denominator has constant coefficient -1, so the identity
  determines all coefficients). `main` is the conjunction.
-/

namespace OMA.S_oeis_a253895

open PowerSeries

/-- The increment of the program at step n. -/
def d (n : ℕ) : ℕ :=
  if n ≤ 7 then n - 1 else if n < 9 then 5 else if n < 10 then 3 else if n < 11 then 4
  else if n % 4 = 0 then 3 else if n % 4 = 1 then 4 else if n % 4 = 2 then 5 else 4

/-- The program's inner running sum (its variable `a`). -/
def b : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => b (n + 1) + d (n + 2)

/-- A253895(n): the program's outer running sum (its variable `p`). -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => a n + b (n + 1)

/-- Barker's conjectures: the closed form for n > 8 and the g.f. -/
theorem main :
    (∀ n : ℕ, 8 < n → (a n : ℂ) = (-4 - Complex.I * (-Complex.I) ^ n + Complex.I * Complex.I ^ n -
      18 * (n : ℂ) + 8 * (n : ℂ) ^ 2) / 4) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X ^ 2 + 1)) =
      -X * (X ^ 12 - 2 * X ^ 10 - X ^ 8 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X ^ 2 + 1) := by
  sorry

end OMA.S_oeis_a253895
