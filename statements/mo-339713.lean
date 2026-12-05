import Mathlib

/-!
# Matrix of high rank mod 2: must it have a large non-singular minor (with disjoint rows and columns)?

Source: https://mathoverflow.net/questions/339713
Credit: @JeremyDevs

Question (MathOverflow 339713, 2019). Let `A` be a `2n`-by-`2n` matrix with entries in `ℤ/2ℤ`
such that, for every `2n`-by-`2n` diagonal matrix `D` with entries in `ℤ/2ℤ`, the matrix `A + D`
has rank `≥ 2n - k`, where `k ≥ 0`. Must there exist an `n`-by-`n` submatrix `B` of `A` with rank
`≥ n - k` and disjoint row and column index sets `I`, `J` (so that `{1, ..., 2n} = I ⊔ J`)?

`main` states the affirmative answer.

Conventions:
* Indices are `Fin (2 * n)`; the row index set is a `Finset` `I` with `I.card = n` and the column
  index set is its complement, so `B = A.submatrix` restricted to rows in `I` and columns in
  `Iᶜ`.
* The inequalities `rank ≥ 2n - k` and `rank ≥ n - k` use truncated subtraction in `ℕ`, which
  agrees with the integer inequalities since ranks are nonnegative.
-/

namespace OMA.S_mo_339713

/-- If `A + D` has rank at least `2n - k` for every diagonal `D` over `ℤ/2ℤ`, then some
`n × n` submatrix of `A` with complementary row and column index sets has rank at least
`n - k`. -/
theorem main : ∀ (n k : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)),
    (∀ d : Fin (2 * n) → ZMod 2, 2 * n - k ≤ (A + Matrix.diagonal d).rank) →
    ∃ I : Finset (Fin (2 * n)), I.card = n ∧
      n - k ≤ (A.submatrix (fun i : {x // x ∈ I} => (i : Fin (2 * n)))
        (fun j : {x // x ∈ Iᶜ} => (j : Fin (2 * n)))).rank := by
  sorry

end OMA.S_mo_339713
