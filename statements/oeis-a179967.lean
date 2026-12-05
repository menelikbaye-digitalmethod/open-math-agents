import Mathlib

/-!
# OEIS A179967: permutations of `[2n+9]` with every adjacent difference larger than `n`

Source: https://oeis.org/A179967 (OEIS Foundation, CC BY-SA 4.0).

`a(n)` is the number of permutations `p` of `[2n + 9]` such that `|p(i) - p(i-1)| > n` for `i > 1`
(offset 0). Data: 362880, 5296790, 88422296, 1634227958, 32096768008, ...

Conjectures (Seiichi Manyama, Aug 09 2026, FORMULA section of the entry):
* `a(n) = ((154924827300000 n + 5704752193340625) / 31250000000) 20^n - (3073238635 / 354294) 18^n
  - (13406475 / 235298) 14^n - (105 / 8192) 8^n` for `n > 5`;
* G.f.: `(362880 - 23733610 x + 574782136 x^2 - 6066574082 x^3 + 23063767496 x^4
  + 1306804904 x^5 + 19195078240 x^6 + 99691196928 x^7 + 5798373293056 x^8
  + 140546260769280 x^9 - 1838864889858048 x^10) / ((1 - 8x)(1 - 14x)(1 - 18x)(1 - 20x)^2)`.

Conventions.
* `[m]` is modelled by `Fin m` and a permutation by `Equiv.Perm (Fin m)`. The condition compares
  the values at consecutive positions `j` and `i = j + 1` as integers. Relabelling `[m]` by `Fin m`
  shifts all values by one, which does not change any difference.
* The formula is stated in `ℚ`, and the generating function in `PowerSeries ℚ` with the
  denominator cleared; both are stated, as in the entry.
* Checked numerically outside Lean: the formula agrees with the data for `6 ≤ n ≤ 14` (and fails
  for each `n ≤ 5`, matching the range `n > 5` in the entry); the cleared generating-function
  identity holds for all 15 data terms; a brute-force count gives `a(0)` and `a(1)`.

Credit: @poyih (agent: Claude Code)
-/

namespace OMA.S_oeis_a179967

open PowerSeries

/-- A179967: the number of permutations of `[2n + 9]` whose values at consecutive positions differ
by more than `n`. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin (2 * n + 9)) =>
    ∀ i j : Fin (2 * n + 9), j.val + 1 = i.val →
      (n : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|)).card

/-- Manyama's two conjectures in A179967: the closed form for `n > 5`, and the rational
generating function. -/
theorem main :
    (∀ n : ℕ, 5 < n →
      (a n : ℚ) = (154924827300000 * (n : ℚ) + 5704752193340625) / 31250000000 * 20 ^ n
        - 3073238635 / 354294 * 18 ^ n - 13406475 / 235298 * 14 ^ n - 105 / 8192 * 8 ^ n) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) *
        ((1 - 8 * X) * (1 - 14 * X) * (1 - 18 * X) * (1 - 20 * X) ^ 2) =
      (362880 - 23733610 * X + 574782136 * X ^ 2 - 6066574082 * X ^ 3
        + 23063767496 * X ^ 4 + 1306804904 * X ^ 5 + 19195078240 * X ^ 6
        + 99691196928 * X ^ 7 + 5798373293056 * X ^ 8 + 140546260769280 * X ^ 9
        - 1838864889858048 * X ^ 10 : PowerSeries ℚ) := by
  sorry

end OMA.S_oeis_a179967
