import Mathlib

/-!
# A159225

R. H. Hardin counts each square array whose consecutive two-by-two blocks sum to 25,
then divides the count by four. The first board size is two. Every cell lies in a
block, so its value is a square between zero and 25. We encode it by its unique
nonnegative square root in `Fin 6`.

Maksym Voznyy's conjectured ordinary generating function is stated with its
denominator cleared. The factor `X ^ 2` implements the sequence offset.

Source: https://oeis.org/A159225
Credit: @darylmartis
-/

namespace OMA.S_oeis_a159225

open PowerSeries

/-- Arrays of side length `k + 2`, encoded by the square root at each cell. -/
def ValidArray (k : ℕ) :=
  { b : Fin (k + 2) → Fin (k + 2) → Fin 6 //
    ∀ i j : Fin (k + 1),
      (b i.castSucc j.castSucc).val ^ 2 + (b i.castSucc j.succ).val ^ 2 +
      (b i.succ j.castSucc).val ^ 2 + (b i.succ j.succ).val ^ 2 = 25 }

/-- The coefficient at board size `k + 2` is one quarter of the array count. -/
noncomputable def quarterCount (k : ℕ) : ℚ :=
  (Nat.card (ValidArray k) : ℚ) / 4

theorem main :
    X ^ 2 * PowerSeries.mk quarterCount *
        ((X - 1) * (2 * X + 1) * (2 * X - 1) * (2 * X ^ 2 - 1)) =
      X ^ 2 * (-7 - 12 * X ^ 4 + 20 * X ^ 3 + 13 * X ^ 2 - 17 * X) := by
  sorry

end OMA.S_oeis_a159225
