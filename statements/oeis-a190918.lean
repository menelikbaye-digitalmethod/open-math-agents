import Mathlib

/-!
# OEIS A190918: arrangements of n copies of 1..4 introduced in order, no equal neighbours

Source: https://oeis.org/A190918
Credit: Sudharsan Rajendiran

A190918(n) (offset 1) is the number of permutations of `n` copies of `1..4` introduced in order
`1..4` with no element equal to another within a distance of `1`: `1, 36, 1721, 94376, ...`.
R. J. Mathar conjectured (Nov 01 2015) the recurrence
`n^3 (n-1) (2n+1) (5n-7) a(n) - 2 (n-1) (415n^5 - 1026n^4 + 727n^3 - 90n^2 - 98n + 36) a(n-1)`
`+ (1630n^4 - 6387n^3 + 7388n^2 + 111n - 3510) (n-2)^2 a(n-2) - 162 (3+5n) (n-2)^2 (n-3)^3 a(n-3) = 0`.
We state it over `ℤ` for all `n ≥ 4` (the first `n` for which `a(n-3)` lies in the offset range).

Conventions: an arrangement is a word `w : Fin (4n) → Fin 4` (letter `j` standing for `j + 1`) in
which each letter occurs exactly `n` times, adjacent letters differ, and the letters are introduced
in order: whenever `w i = j`, every letter `j' < j` occurs at some position before `i`. This
reproduces the data (checked for `n ≤ 22`, together with the recurrence for `4 ≤ n ≤ 22`).
-/

namespace OMA.S_oeis_a190918

/-- A190918(n): the number of such arrangements of `n` copies of `1..4`. -/
def a (n : ℕ) : ℕ :=
  ((((Finset.univ : Finset (Fin (4 * n) → Fin 4)).filter
    (fun w => ∀ j : Fin 4, (Finset.univ.filter fun i => w i = j).card = n)).filter
    (fun w => ∀ i j : Fin (4 * n), (j : ℕ) = (i : ℕ) + 1 → w i ≠ w j)).filter
    (fun w => ∀ i : Fin (4 * n), ∀ j : Fin 4, j < w i → ∃ i' : Fin (4 * n), i' < i ∧ w i' = j)).card

/-- Conjecture (R. J. Mathar): the order-3 holonomic recurrence, for all `n ≥ 4`. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    (n : ℤ) ^ 3 * (n - 1) * (2 * n + 1) * (5 * n - 7) * a n
      - 2 * ((n : ℤ) - 1) * (415 * n ^ 5 - 1026 * n ^ 4 + 727 * n ^ 3 - 90 * n ^ 2 - 98 * n + 36)
        * a (n - 1)
      + (1630 * (n : ℤ) ^ 4 - 6387 * n ^ 3 + 7388 * n ^ 2 + 111 * n - 3510) * ((n : ℤ) - 2) ^ 2
        * a (n - 2)
      - 162 * (3 + 5 * (n : ℤ)) * ((n : ℤ) - 2) ^ 2 * ((n : ℤ) - 3) ^ 3 * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a190918
