import Mathlib

/-!
# OEIS A172671: 3n X 6 arrays with entries 0..2, row sums 2 and column sums n

Source: https://oeis.org/A172671
Credit: Sudharsan Rajendiran

A172671(n) is the number of `3n X 6` arrays with entries in `0..2`, all row sums 2 and all column
sums `n`. Christoph Koutschan conjectured (Feb 26 2023) a linear recurrence of order 4 and degree 13,
stated here for all `n ≥ 1` (offset 1). The asymptotic claim in the entry is omitted.

Conventions: an array is `f : Fin (3 * n) → Fin 6 → Fin 3`, entries read as natural numbers.
-/

namespace OMA.S_oeis_a172671

/-- A172671(n): the number of `3n X 6` arrays over `0..2` with row sums 2 and column sums `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (3 * n) → Fin 6 → Fin 3)).filter
    (fun f => (∀ i, ∑ j, (f i j : ℕ) = 2) ∧ ∀ j, ∑ i, (f i j : ℕ) = n)).card

/-- Koutschan's conjectured recurrence, for `n ≥ 1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ((n : ℤ) + 2) * ((n : ℤ) + 3) ^ 3 * (3784 * (n : ℤ) ^ 4 + 32164 * (n : ℤ) ^ 3 + 100749
        * (n : ℤ) ^ 2 + 137862 * (n : ℤ) + 69678) * ((n : ℤ) + 4) ^ 5 * (a (n + 4) : ℤ) -
        ((n : ℤ) + 2) * ((n : ℤ) + 3) ^ 3 * (3 * (n : ℤ) + 10) * (3 * (n : ℤ) + 11) *
        (3799136 * (n : ℤ) ^ 7 + 72183584 * (n : ℤ) ^ 6 + 579689880 * (n : ℤ) ^ 5 +
        2548427912 * (n : ℤ) ^ 4 + 6617561702 * (n : ℤ) ^ 3 + 10141503096 * (n : ℤ) ^ 2 +
        8487349821 * (n : ℤ) + 2991586122) * (a (n + 3) : ℤ) - 9 * ((n : ℤ) + 2) * (3 * (n :
        ℤ) + 7) * (3 * (n : ℤ) + 8) * (3 * (n : ℤ) + 10) * (3 * (n : ℤ) + 11) * (10844944 *
        (n : ℤ) ^ 8 + 222321352 * (n : ℤ) ^ 7 + 1973930222 * (n : ℤ) ^ 6 + 9916013134 * (n :
        ℤ) ^ 5 + 30831383530 * (n : ℤ) ^ 4 + 60768378830 * (n : ℤ) ^ 3 + 74160044251 * (n :
        ℤ) ^ 2 + 51243135187 * (n : ℤ) + 15352797306) * (a (n + 2) : ℤ) + 9 * (3 * (n : ℤ) +
        4) * (3 * (n : ℤ) + 5) * (3 * (n : ℤ) + 7) * (3 * (n : ℤ) + 8) * (3 * (n : ℤ) + 10)
        * (3 * (n : ℤ) + 11) * (29681696 * (n : ℤ) ^ 7 + 504588832 * (n : ℤ) ^ 6 +
        3602458816 * (n : ℤ) ^ 5 + 14001842392 * (n : ℤ) ^ 4 + 32010306742 * (n : ℤ) ^ 3 +
        43078657918 * (n : ℤ) ^ 2 + 31639900193 * (n : ℤ) + 9799573455) * (a (n + 1) : ℤ) +
        416745 * ((n : ℤ) + 1) * (3 * (n : ℤ) + 1) * (3 * (n : ℤ) + 2) * (3 * (n : ℤ) + 4) *
        (3 * (n : ℤ) + 5) * (3 * (n : ℤ) + 7) * (3 * (n : ℤ) + 8) * (3 * (n : ℤ) + 10) * (3
        * (n : ℤ) + 11) * (3784 * (n : ℤ) ^ 4 + 47300 * (n : ℤ) ^ 3 + 219945 * (n : ℤ) ^ 2 +
        450988 * (n : ℤ) + 344237) * (a n : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a172671
