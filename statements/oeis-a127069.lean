import Mathlib

/-!
# A127069: Number of lines in a Pauli graph of order n

Source: https://oeis.org/A127069

Conjectures (FORMULA section of the entry, Colin Barker, May 28 2019):
"G.f.: 3*x^2*(5 - 20*x + 16*x^2) / ((1 - x)*(1 - 2*x)*(1 - 4*x)).
a(n) = 7*a(n-1) - 14*a(n-2) + 8*a(n-3) for n>4.
a(n) = (2 + 3*2^n + 4^n) / 2 for n>1."

Conventions and interpretation choices.
* IMPORTANT: the entry does not define the Pauli graph or its lines; it refers to Table 5, p. 11,
  of Planat and Saniga for "other invariants and a(n)". The only explicit definition in the entry
  is its PARI program (Michel Marcus, May 28 2019):
  `a(n) = my(t=2^(n-1), alfa=2^t-1, s=2*alfa); (t+1)*(s*t+alfa)/alfa`.
  The definition `a` below is this program, transcribed literally with natural-number arithmetic
  (t = 2^(n-1), alfa = 2^t - 1, s = 2*alfa; the final division is the natural-number division,
  and for n >= 1 the subtraction 2^t - 1 does not truncate and alfa > 0). So the statement is
  Barker's three conjectured formulas for the sequence as computed by the program of the entry;
  it does not formalise Pauli graphs.
* Offset 2, as in the entry: the terms are a(2), a(3), ...; `a 0` and `a 1` are not terms of the
  sequence and are not used.
* The g.f. is the ordinary generating function Sum_{n>=2} a(n) x^n (the factor x^2 matches the
  offset), as a formal power series over ℤ; the quotient is stated in the multiplied-out form
  g.f. * ((1 - x)(1 - 2x)(1 - 4x)) = 3x^2(5 - 20x + 16x^2).
* The recurrence is stated in ℤ for every n > 4, and the closed form for every n > 1 with the
  natural-number division by 2 (the numerator 2 + 3*2^n + 4^n is even for n >= 1).

Data checks (by `#eval`): `a 2, ..., a 13` equal all 12 DATA terms of A127069
(15, 45, 153, 561, 2145, 8385, 33153, 131841, 525825, 2100225, 8394753, 33566721).

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a127069

/-- A127069(n) for n ≥ 2, following the PARI program of the entry:
`t = 2^(n-1), alfa = 2^t - 1, s = 2*alfa, a(n) = (t+1)*(s*t+alfa)/alfa`. -/
def a (n : ℕ) : ℕ :=
  (2 ^ (n - 1) + 1) * (2 * (2 ^ 2 ^ (n - 1) - 1) * 2 ^ (n - 1) + (2 ^ 2 ^ (n - 1) - 1)) /
    (2 ^ 2 ^ (n - 1) - 1)

/-- Barker's conjectures: the generating function, the recurrence for n > 4 and the closed form
for n > 1. -/
theorem main :
    (PowerSeries.mk (fun n => if 2 ≤ n then (a n : ℤ) else 0) *
        ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * (1 - 4 * PowerSeries.X)) =
      3 * PowerSeries.X ^ 2 * (5 - 20 * PowerSeries.X + 16 * PowerSeries.X ^ 2)) ∧
    (∀ n : ℕ, 4 < n → (a n : ℤ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)) ∧
    (∀ n : ℕ, 1 < n → a n = (2 + 3 * 2 ^ n + 4 ^ n) / 2) := by
  sorry

end OMA.S_oeis_a127069
