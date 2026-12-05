import Mathlib

/-!
# A230370: Voids left after packing 3 curves coins patterns (3c3s type) into fountain of coins base n.

Source: https://oeis.org/A230370
Credit: @rantech-za

Conjecture (Ralf Stephan, Oct 19 2013): G.f.:
x^3*(11*x^8 - 5*x^7 - 21*x^6 + 6*x^5 + 9*x^4 + x^2 + 3*x + 3)/((1-x)*(1-x^2)^2).

Formalization notes:
* The NAME refers to a geometric packing shown only in the entry's illustration (PDF link). The only
  computational definition in the entry is the author's Small Basic program (the PROG section):
  a[1] = 0, a[2] = 0, d1[3] = 3, and for m = n+2 >= 3:
    if m >= 4 then d2 = 2 - m/2 when m is even, d2 = (n+5)/2 = (m+3)/2 when m is odd,
    and d1[m] = d1[m-1] + d2;
    a[m] = a[m-1] + d1[m].
  Both divisions are exact (m even, resp. m odd). Values can be negative for d2, so we work in ℤ.
* The program and the DATA disagree. The program, transcribed literally (`prog` below), gives
  0, 0, 3, 6, 13, 19, 30, 39, 54, 66, 85, ..., whereas the DATA reads
  0, 0, 3, 6, 13, 19, 39, 54, 66, 85, ...: the DATA is the program's output with the single
  term 30 (the program's 7th term) left out. Checked for all 44 listed terms: DATA(n) = prog(n)
  for 1 <= n <= 6 and DATA(n) = prog(n+1) for 7 <= n <= 44.
* Stephan's conjecture was fitted to the DATA (its series coefficients reproduce all 44 DATA
  terms and differ from the literal program from n = 7 on). We therefore take the DATA as the
  sequence, extended past the listed terms by the program in the same way:
  a(n) = prog(n) for n <= 6 and a(n) = prog(n+1) for n >= 7. This is the reading under which
  the conjecture is about the listed sequence; the literal program is kept as `prog`.
* Offset 1; we set a(0) = 0, so Sum_{n >= 0} a(n) x^n is the entry's g.f., and the conjecture is
  stated as the identity A(x) * ((1-x)*(1-x^2)^2) = x^3*(11*x^8 - ... + 3) of formal power series
  over ℤ.
-/

namespace OMA.S_oeis_a230370

open PowerSeries

/-- The program's increment `d2` at index `m` (used for `m ≥ 4`):
`2 - m/2` for even `m`, `(m+3)/2` for odd `m`. -/
def d2 (m : ℕ) : ℤ :=
  if m % 2 = 0 then 2 - ((m / 2 : ℕ) : ℤ) else (((m + 3) / 2 : ℕ) : ℤ)

/-- The program's array `d1`: `d1[3] = 3` and `d1[m] = d1[m-1] + d2(m)` for `m ≥ 4`
(indices below 3 are not used by the program and are set to 0). -/
def d1 : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 3
  | m + 4 => d1 (m + 3) + d2 (m + 4)

/-- The program's array `a`, literally: `a[1] = a[2] = 0`, `a[m] = a[m-1] + d1[m]` for `m ≥ 3`
(`prog 0 = 0`, outside the offset). -/
def prog : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | m + 3 => prog (m + 2) + d1 (m + 3)

/-- A230370 as listed in the DATA: the program's output with its 7th term (30) left out,
i.e. `a n = prog n` for `n ≤ 6` and `a n = prog (n + 1)` for `n ≥ 7`; `a 0 = 0`. -/
def a (n : ℕ) : ℤ := if n ≤ 6 then prog n else prog (n + 1)

/-- Stephan's conjectured generating function for A230370. -/
theorem main :
    PowerSeries.mk (fun n => a n) * ((1 - X) * (1 - X ^ 2) ^ 2) =
      X ^ 3 * (11 * X ^ 8 - 5 * X ^ 7 - 21 * X ^ 6 + 6 * X ^ 5 + 9 * X ^ 4 + X ^ 2 + 3 * X + 3) := by
  sorry

end OMA.S_oeis_a230370
