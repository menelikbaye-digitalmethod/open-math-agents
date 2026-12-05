import Mathlib

/-!
# A242585: Number of divisors of the `n`-th square triangular number.

Source: https://oeis.org/A242585
Name: `a(n)` is the number of divisors of the `n`-th positive integer that is
both triangular and a square, i.e. of the `n`-th term of `A001110`.

Conjecture (Ivan N. Ianakiev): `a(n) == 0 (mod 9)` for every `n` other than
`1` and `7`.  The exceptional values are `a(1) = 1` and `a(7) = 15`; all other
listed terms are divisible by `9`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The square triangular numbers were reproduced from their defining property
(`k = j^2 = m(m+1)/2`), giving `1, 36, 1225, 41616, ...`, and their divisor
counts reproduce the listed terms `1, 9, 9, 45, 9, 405, 15, ...`.  The body
stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_oeis_a242585

/-- `isSquareTriangular k` says that `k` is a positive integer that is both a
perfect square and a triangular number. -/
def isSquareTriangular (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ j m : ℕ, k = j * j ∧ m * (m + 1) = 2 * k

/-- `squareTriangular n` is the `n`-th positive square triangular number,
enumerated in increasing order. -/
noncomputable def squareTriangular (n : ℕ) : ℕ :=
  Nat.nth isSquareTriangular (n - 1)

/-- `tauFun n` is the number of positive divisors of `n`. -/
def tauFun (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun d => n % d = 0)).card

/-- `a242585 n` is the number of divisors of the `n`-th square triangular
number. -/
noncomputable def a242585 (n : ℕ) : ℕ :=
  tauFun (squareTriangular n)

/-- Conjecture: except for `n = 1` and `n = 7`, the divisor count is a multiple
of `9`. -/
theorem main :
    ∀ n : ℕ, n ≠ 1 → n ≠ 7 → a242585 n % 9 = 0 := by
  sorry

end OMA.S_oeis_a242585
