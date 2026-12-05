import Mathlib

/-!
# A369580: a(n) := f(n, n), where f(0,0) = 1/3, f(0,k) = 0 and f(k,0) = 3^(k-1) if k > 0, and f(n, m) = f(n, m-1) + f(n-1, m) + 3*f(n-1, m-1) otherwise.

Source: https://oeis.org/A369580
Credit: @xor2k

Formula section of A369580 (unsigned line, hence by the author of the entry, Tadayoshi Kamegai,
Jan 26 2024):
  9*a(n) - a(n+1) = 2*A162326(n) (conjectured).

This is the only conjecture of the row and it is stated completely. Not stated: the comment
'It appears that a(n) for any n is divisible by 2^(A001511(n))', which is a separate sentence
(a different observation in the comment section, not part of the catalogue row).

Conventions:
* `f` is the table of the name of A369580, with rational values because f(0,0) = 1/3:
  f(0,0) = 1/3, f(0,k) = 0 and f(k,0) = 3^(k-1) for k > 0, and
  f(n,m) = f(n,m-1) + f(n-1,m) + 3*f(n-1,m-1) for n, m > 0. `a n = f n n` (offset 1; the
  terms a(n), n ≥ 1, are integers, a(0) = 1/3 is not a term of the sequence).
* `b` is A162326 by its own definition (name of that entry, offset 0): b(0) = b(1) = 1 and
  n*b(n) = 2*(-7+5*n)*b(n-1) + 9*(2-n)*b(n-2) for n ≥ 2, solved for b(n) in ℚ (division by
  n ≠ 0; the values are integers).
* The identity is stated in ℚ for every n ≥ 1 (the offset of A369580). At n = 0, which is
  outside the sequence, it would read 9*(1/3) - 2 = 2 and is false.

Numerical check: a Python copy of these definitions gives
a(1..22) = 2, 16, 138, 1216, 10802, 96336, 861114, 7708416, 69072354, 619380496, 5557080938,
49879087296, 447852531986, 4022246329936, 36132550233498, 324645166734336, 2917340834679234,
26219438520320016, 235672871308226634, 2118552629658530496, 19046140604787232242,
171241206828437556816 and
b(0..21) = 1, 1, 3, 13, 71, 441, 2955, 20805, 151695, 1135345, 8671763, 67320573, 529626839,
4213228969, 33833367963, 273892683573, 2232832964895, 18314495896545, 151037687326755,
1251606057754605, 10416531069771111, 87029307323766681;
compared with DATA: identical for all 22 terms of A369580 and all 22 terms of A162326.
The identity was checked exactly for 1 ≤ n < 70.
-/

namespace OMA.S_oeis_a369580

/-- The table f of the name of A369580. -/
def f : ℕ → ℕ → ℚ
  | 0, 0 => 1 / 3
  | 0, _ + 1 => 0
  | k + 1, 0 => 3 ^ k
  | n + 1, m + 1 => f (n + 1) m + f n (m + 1) + 3 * f n m

/-- A369580 (offset 1): a(n) = f(n, n). -/
def a (n : ℕ) : ℚ := f n n

/-- A162326 (offset 0): b(0) = b(1) = 1, n*b(n) = 2*(-7+5*n)*b(n-1) + 9*(2-n)*b(n-2). -/
def b : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | n + 2 => (2 * (-7 + 5 * ((n : ℚ) + 2)) * b (n + 1) + 9 * (2 - ((n : ℚ) + 2)) * b n) /
      ((n : ℚ) + 2)

/-- The conjectured formula: 9*a(n) - a(n+1) = 2*A162326(n) for n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 9 * a n - a (n + 1) = 2 * b n := by
  sorry

end OMA.S_oeis_a369580
