import Mathlib

/-!
# A249852: a(n) is the total number of pentagons on the left or the right of the vertical symmetry axis of a pentagon expansion (vertex to vertex) after n iterations.

Source: https://oeis.org/A249852
Credit: @marcusbuffett

The sequence is due to Kival Ngaokrajang (offset 0, data 0, 2, 7, 14, 23, 35, 50, 67, 86, 108,
133, 160, ...). Its formula section records:
  Conjectures from Colin Barker, Mar 07 2015:
    a(n) = 3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5).
    G.f.: -x*(x^3+x^2+x+2) / ((x-1)^3*(x^2+1)).
  Conjectured e.g.f.: (exp(x)*(1 + 8*x + 5*x^2) - cos(x) - sin(x))/4. - Stefano Spezia, Feb 23 2025
`main` states all three, as a conjunction, in this order.

Formalization notes (the reading used for the formalization of the program-defined pentagon
expansion entry https://oeis.org/A253687):
* The terms of the entry were computed by its PARI program (by the author of the sequence), and
  `a` follows that program: `a(0) = 0`, `a(1) = 2`, and for n >= 2 a running sum `b n` (the
  program's variable a, with b 1 = 2) grows by an increment `d n` (the program's variable d) and
  a(n) = a(n-1) + b n (the program's variable s). In the program the increment is 2 when
  `Mod(n,4)==3` or `Mod(n,4)==4`, and 3 otherwise; in PARI `Mod(n,4)==4` holds exactly when
  n == 0 (mod 4), since the integer 4 is compared modulo 4. This reproduces all 53 terms of the
  data (n = 0..52).
* The recurrence is stated in `ℤ` for every n >= 5, where all five earlier terms exist.
* The ordinary generating function has the factor x, so it is the series `∑ a(n) x^n`; it is
  stated with the denominator cleared, in `PowerSeries ℤ`.
* The exponential generating function is `∑ a(n) x^n / n!` in `PowerSeries ℚ`, with Mathlib's
  `exp`, `cos` and `sin` series; it is stated multiplied by 4.
-/

namespace OMA.S_oeis_a249852

open PowerSeries

/-- The increment of the program at step n >= 2: 2 when n == 0 or 3 (mod 4), else 3. -/
def d (n : ℕ) : ℕ := if n % 4 = 0 ∨ n % 4 = 3 then 2 else 3

/-- The program's running sum (its variable `a`), from b 1 = 2. -/
def b : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => b (n + 1) + d (n + 2)

/-- A249852(n): the program's outer running sum (its variable `s`), with a(0) = 0. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => a (n + 1) + b (n + 2)

/-- Barker's recurrence and generating function, and Spezia's exponential generating function. -/
theorem main :
    (∀ n : ℕ, 5 ≤ n → (a n : ℤ) =
      3 * a (n - 1) - 4 * a (n - 2) + 4 * a (n - 3) - 3 * a (n - 4) + a (n - 5)) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X ^ 2 + 1)) =
      -(X * (X ^ 3 + X ^ 2 + X + 2))) ∧
    ((4 : PowerSeries ℚ) * PowerSeries.mk (fun n => (a n : ℚ) / (n.factorial : ℚ)) =
      exp ℚ * (1 + 8 * X + 5 * X ^ 2) - cos ℚ - sin ℚ) := by
  sorry

end OMA.S_oeis_a249852
