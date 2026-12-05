import Mathlib

/-!
# OEIS A215570: arrangements of n copies of 1..5 with partial sums at most the average

Source: https://oeis.org/A215570
Credit: Sudharsan Rajendiran

A215570(n) is the number of permutations of `n` indistinguishable copies of `1..5` with every
partial sum `≤` the same partial sum averaged over all permutations. Manuel Kauers and Christoph
Koutschan conjectured (Mar 02 2023) a linear recurrence of order 3 and degree 15, which we state
for all `n ≥ 0` exactly as given in the entry.

Conventions: offset 0. An arrangement is a word `w : Fin (5 * n) → Fin 5` (the letter `v`
standing for the value `v + 1`) in which every value occurs exactly `n` times. Averaged over all
arrangements, the sum of the first `j` entries is `3 j`, so the condition is that for every
`j ≤ 5 n` the sum of the first `j` values is at most `3 j`.
-/

namespace OMA.S_oeis_a215570

/-- Sum of the first `j` values of the word `w` (letter `v` has value `v + 1`). -/
def psum {m : ℕ} (w : Fin m → Fin 5) (j : ℕ) : ℕ :=
  ∑ i : Fin m, if i.val < j then (w i : ℕ) + 1 else 0

/-- A215570(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (5 * n) → Fin 5)).filter
    (fun w => (∀ v : Fin 5, (Finset.univ.filter fun i => w i = v).card = n) ∧
      ∀ j : ℕ, j ≤ 5 * n → psum w j ≤ 3 * j)).card

/-- The conjectured order-3 recurrence (Kauers and Koutschan). -/
theorem main : ∀ n : ℕ,
    3 * ((n : ℤ) + 1) * (n + 2) ^ 3 * (n + 4) ^ 2 * (3 * n + 8) * (3 * n + 10) *
        (65 * n ^ 3 + 398 * n ^ 2 + 781 * n + 496) * (n + 3) ^ 4 * a (n + 3) -
      20 * ((n : ℤ) + 1) * (n + 2) ^ 3 * (5 * n + 11) * (5 * n + 12) * (5 * n + 13) *
        (5 * n + 14) * (910 * n ^ 5 + 11032 * n ^ 4 + 52047 * n ^ 3 + 119686 * n ^ 2 +
          134365 * n + 58980) * (n + 3) ^ 2 * a (n + 2) +
      25 * ((n : ℤ) + 1) * (n + 2) * (5 * n + 6) * (5 * n + 7) * (5 * n + 8) * (5 * n + 9) *
        (5 * n + 11) * (5 * n + 12) * (5 * n + 13) * (5 * n + 14) *
        (2015 * n ^ 5 + 24428 * n ^ 4 + 114387 * n ^ 3 + 258294 * n ^ 2 + 281088 * n +
          118368) * a (n + 1) -
      250 * (5 * (n : ℤ) + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) * (5 * n + 6) *
        (5 * n + 7) * (5 * n + 8) * (5 * n + 9) * (5 * n + 11) * (5 * n + 12) * (5 * n + 13) *
        (5 * n + 14) * (65 * n ^ 3 + 593 * n ^ 2 + 1772 * n + 1740) * a n = 0 := by
  sorry

end OMA.S_oeis_a215570
