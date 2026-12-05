import Mathlib

/-!
# OEIS A100434: Dement's conjectured relations between companion sequences

Source: https://oeis.org/A100434 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Entry A100434 (N. J. A. Sloane, Nov 21 2004, suggested by correspondence from Creighton Dement),
offset 0: Expansion of g.f. (1+x)*(3+x)/(1+6*x^2+x^4). Data: 3, 4, -17, -24, 99, 140, ...
Comment (Creighton Dement, Dec 18 2004): Define b(2n) = c(2n+1), b(2n+1) = c(2n);
(c(n)) = (1, -3, -7, 17, 41, -99, -239, 577, ...), with c(2n) = ((-1)^n)*A002315(n) and
c(2n+1) = ((-1)^(n+1))*A001541(n+1). (d(n)) = (2, 4, -10, -24, 58, 140, -338, -816, ...), with
d(2n) = ((-1)^n)*A075870(n), d(2n+1) = ((-1)^n)*A005319(n+1). (e(n)) = (1, -1, -5, 5, 29, -29, ...),
e(2n) = d(2n)/2, e(2n+1) = - d(2n)/2. (f(n)) = (2, 2, -12, -12, 70, 70, ...), f(2n) = f(2n+1) =
d(2n+1)/2. (g(n)) = (0, -3, 0, 17, 0, -99, ...), g(2n) = 0, g(2n+1) = c(2n+1). Then a(2n) = -c(2n+1),
a(2n+1) = d(2n+1) and we have the following conjectures: c(n) + d(n) = e(n) + f(n) = g(n) + a(n);
c(n) + d(n) = b(n).

Formalization notes:
* A002315, A001541, A075870, A005319 are the sequences satisfying x(n+2) = 6*x(n+1) - x(n) with
  initial terms (1, 7), (1, 3), (2, 10), (0, 4) respectively (offset 0).
* c, d, e, f, g, b are defined for n >= 0 by the stated parity formulas; the divisions by 2 are
  exact integer divisions. The conjecture is stated for all n >= 0 as the conjunction of
  c+d = e+f, e+f = g+a and c+d = b, with a(n) the coefficient of x^n in the rational function.
* Controls: the definitions give c = 1, -3, -7, 17, 41, ..., d = 2, 4, -10, -24, 58, ...,
  e = 1, -1, -5, 5, 29, ..., f = 2, 2, -12, -12, 70, ..., g = 0, -3, 0, 17, 0, ... as listed.
  At n = 0 they give c+d = 3, e+f = 3, b = c(1) = -3.
-/

namespace OMA.S_oeis_a100434

/-- A002315: 1, 7, 41, 239, ... -/
def nsw : ℕ → ℤ
  | 0 => 1
  | 1 => 7
  | (n + 2) => 6 * nsw (n + 1) - nsw n

/-- A001541: 1, 3, 17, 99, ... -/
def s1541 : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | (n + 2) => 6 * s1541 (n + 1) - s1541 n

/-- A075870: 2, 10, 58, 338, ... -/
def s75870 : ℕ → ℤ
  | 0 => 2
  | 1 => 10
  | (n + 2) => 6 * s75870 (n + 1) - s75870 n

/-- A005319: 0, 4, 24, 140, ... -/
def s5319 : ℕ → ℤ
  | 0 => 0
  | 1 => 4
  | (n + 2) => 6 * s5319 (n + 1) - s5319 n

/-- c(2n) = (-1)^n*A002315(n), c(2n+1) = (-1)^(n+1)*A001541(n+1). -/
def c (n : ℕ) : ℤ :=
  if n % 2 = 0 then (-1) ^ (n / 2) * nsw (n / 2) else (-1) ^ (n / 2 + 1) * s1541 (n / 2 + 1)

/-- d(2n) = (-1)^n*A075870(n), d(2n+1) = (-1)^n*A005319(n+1). -/
def d (n : ℕ) : ℤ :=
  if n % 2 = 0 then (-1) ^ (n / 2) * s75870 (n / 2) else (-1) ^ (n / 2) * s5319 (n / 2 + 1)

/-- b(2n) = c(2n+1), b(2n+1) = c(2n). -/
def b (n : ℕ) : ℤ := if n % 2 = 0 then c (n + 1) else c (n - 1)

/-- e(2n) = d(2n)/2, e(2n+1) = -d(2n)/2. -/
def e (n : ℕ) : ℤ := if n % 2 = 0 then d n / 2 else -(d (n - 1) / 2)

/-- f(2n) = f(2n+1) = d(2n+1)/2. -/
def f (n : ℕ) : ℤ := d (2 * (n / 2) + 1) / 2

/-- g(2n) = 0, g(2n+1) = c(2n+1). -/
def g (n : ℕ) : ℤ := if n % 2 = 0 then 0 else c n

/-- The generating function (1+x)*(3+x)/(1+6*x^2+x^4) over the rationals. -/
noncomputable def A : PowerSeries ℚ :=
  (1 + PowerSeries.X) * (3 + PowerSeries.X) * (1 + 6 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4)⁻¹

example : (List.range 8).map c = [1, -3, -7, 17, 41, -99, -239, 577] := by decide
example : (List.range 8).map d = [2, 4, -10, -24, 58, 140, -338, -816] := by decide
example : (List.range 8).map e = [1, -1, -5, 5, 29, -29, -169, 169] := by decide
example : (List.range 8).map f = [2, 2, -12, -12, 70, 70, -408, -408] := by decide
example : (List.range 8).map g = [0, -3, 0, 17, 0, -99, 0, 577] := by decide

/-- Dement's conjectures: c+d = e+f = g+a and c+d = b. -/
theorem main : ∀ n : ℕ,
    ((c n + d n : ℤ) : ℚ) = ((e n + f n : ℤ) : ℚ) ∧
    ((e n + f n : ℤ) : ℚ) = (g n : ℚ) + PowerSeries.coeff n A ∧
    ((c n + d n : ℤ) : ℚ) = (b n : ℚ) := by
  sorry

end OMA.S_oeis_a100434
