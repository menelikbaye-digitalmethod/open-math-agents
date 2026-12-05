import Mathlib

/-!
# OEIS A248336: smallest number whose Levenshtein distance to its reversal is n

Source: https://oeis.org/A248336
Credit: Sudharsan Rajendiran

A248336(n) is the smallest number `m` such that the Levenshtein distance of `m` and its reversal
equals `n` (offset 0; data `0, 10, 12, 1000, 1022, 100000, 100222, ...`). Colin Barker conjectured
(Oct 07 2014) that `a(n) = 111 a(n-2) - 1110 a(n-4) + 1000 a(n-6)` for `n > 6`, with the empirical
g.f. `-2x(50x^5 + 50x^4 - 155x^3 - 55x^2 + 6x + 5) / ((x-1)(x+1)(10x-1)(10x+1)(10x^2-1))`. We state
both, the g.f. as an identity of formal power series over `ℚ` with the denominator multiplied
across (here `a(0) = 0`, matching the factor `x`).

Conventions: as in A248327, the reversal of `m` is the number `rev m` (A004086) obtained by
reversing the decimal digits of `m` (leading zeros dropped, so `rev 10 = 1`), and the distance is
the Levenshtein (unit-cost insertion, deletion, substitution) distance between the decimal digit
strings of `m` and `rev m`. We compare the little-endian digit lists `Nat.digits 10`, which gives
the same distance as the usual big-endian strings since reversing both strings preserves the
distance. The number `0` has the empty digit string.
-/

namespace OMA.S_oeis_a248336

/-- Levenshtein edit distance between two lists, with unit costs for insertion, deletion and
substitution. -/
def lev : List ℕ → List ℕ → ℕ
  | [], ys => ys.length
  | x :: xs, [] => xs.length + 1
  | x :: xs, y :: ys =>
    min (min (lev xs (y :: ys) + 1) (lev (x :: xs) ys + 1)) (lev xs ys + if x = y then 0 else 1)

/-- The decimal reversal of `m` (A004086). -/
def rev (m : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 m).reverse

/-- A248327(m): the Levenshtein distance between the decimal strings of `m` and its reversal. -/
def levRev (m : ℕ) : ℕ := lev (Nat.digits 10 m) (Nat.digits 10 (rev m))

/-- A248336(n): the smallest `m` with `levRev m = n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | levRev m = n}

open PowerSeries in
theorem main :
    (∀ n : ℕ, 6 < n →
      (a n : ℤ) = 111 * a (n - 2) - 1110 * a (n - 4) + 1000 * a (n - 6)) ∧
    (PowerSeries.mk fun n => (a n : ℚ)) *
        ((X - 1) * (X + 1) * (10 * X - 1) * (10 * X + 1) * (10 * X ^ 2 - 1)) =
      -2 * X * (50 * X ^ 5 + 50 * X ^ 4 - 155 * X ^ 3 - 55 * X ^ 2 + 6 * X + 5) := by
  sorry

end OMA.S_oeis_a248336
