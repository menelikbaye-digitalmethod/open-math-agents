import Mathlib

/-!
# A283431: a(n) is the number of zeros of the Hermite H(n, x) polynomial in the open interval (-1, +1).

Source: https://oeis.org/A283431
Credit: @ivillar

Status: false as stated (counterexample n = 5: a(5) = 3, but A257564(7) = 1), kept as the target
of a disproof.

Conjecture (formula section of A283431, Michel Lagneau, May 16 2017): a(n) = A257564(n+2).

A283431 (offset 0): data 0, 1, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3, 4, 3, 4, ...
Example of the entry: a(5) = 3 because the zeros of H(5,x) = 32x^5 - 160x^3 + 120x are
x1 = -2.0201828..., x2 = -.9585724..., x3 = 0., x4 = .9585724... and x5 = 2.020182..., with the
three roots x2, x3 and x4 in the open interval (-1, +1).

A257564 (offset 0): irregular triangle read by rows: T(n,k) = r(n+k)+r(n-k) with
r(n) = (n-(n mod 2))/2 for n>=0 and -n<=k<=n; data 0, 1, 0, 1, 2, 1, 2, 1, 2, 3, ...

Formalization notes:
* `H n` is the (physicists') Hermite polynomial, by the recurrence recorded in the entry:
  H(0,x) = 1, H(1,x) = 2x, H(n,x) = 2x H(n-1,x) - 2(n-1) H(n-2,x), as a real polynomial. a(n) is
  the number of real x with -1 < x < 1 and H(n,x) = 0 (`Set.ncard`; the zeros of H(n,x) are
  simple, so counting with or without multiplicity is the same).
* A257564: row n of the triangle has the 2n+1 entries T(n,k), k = -n..n, so the rows before row
  n hold n^2 entries; the term of index i is in row n = floor(sqrt(i)), at position
  j = i - n^2 = k + n, and T(n,k) = r(j) + r(2n - j). This reproduces the 81 terms of the data
  of A257564.
* The conjecture is stated for every n ≥ 0 (offset 0). On the data it fails at n = 5, 12, 21,
  32, 45: at n = 5, A257564(7) = T(2,1) = r(3) + r(1) = 1, while a(5) = 3 (the zeros 0 and
  ±sqrt((5 - sqrt 10)/2) = ±0.9585...).
-/

namespace OMA.S_oeis_a283431

open Polynomial

/-- The Hermite polynomial H(n, x): H(0) = 1, H(1) = 2x, H(n+2) = 2x H(n+1) - 2(n+1) H(n). -/
noncomputable def H : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 2 * X
  | n + 2 => 2 * X * H (n + 1) - 2 * ((n : ℝ[X]) + 1) * H n

/-- A283431(n): the number of zeros of H(n, x) in the open interval (-1, 1). -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {x : ℝ | -1 < x ∧ x < 1 ∧ (H n).eval x = 0}

/-- r(m) = (m - (m mod 2))/2. -/
def r (m : ℕ) : ℕ := (m - m % 2) / 2

/-- A257564(i): the entry T(n, k) = r(n+k) + r(n-k) of the triangle, where n = floor(sqrt(i)) is
the row and j = i - n^2 = k + n the position in the row. -/
def A257564 (i : ℕ) : ℕ :=
  r (i - Nat.sqrt i * Nat.sqrt i) + r (2 * Nat.sqrt i - (i - Nat.sqrt i * Nat.sqrt i))

/-- The conjecture of the entry: a(n) = A257564(n+2). -/
theorem main : ∀ n : ℕ, a n = A257564 (n + 2) := by
  sorry

end OMA.S_oeis_a283431
