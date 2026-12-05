import Mathlib

/-!
# Numbers whose squarest rectangle has larger semiperimeter than the next

Source: https://oeis.org/A385812
Credit: @stoyanov-x

OEIS A063655 gives the smallest semiperimeter `a + b` of an integral rectangle
with `a * b = n`. OEIS A385812 consists of the positive integers `n` for which
that value is strictly larger for `n` than for `n + 1`.

The three statements below are the conjectures attributed to Lai and Reinfeld
on the OEIS page.
-/

open Filter
open scoped Topology

namespace OMA.S_oeis_a385812

/-- The smallest semiperimeter of an integral rectangle of area `n`
(OEIS A063655). -/
noncomputable def squarestSemiperimeter (n : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ a ∈ n.divisors, s = a + n / a}

/-- A positive integer is an LR number when the squarest-rectangle
semiperimeter strictly drops upon passing to the next integer. -/
def isTerm (n : ℕ) : Prop :=
  0 < n ∧ squarestSemiperimeter n > squarestSemiperimeter (n + 1)

/-- The increasing enumeration of the LR numbers, beginning with `5`. -/
noncomputable def a (n : ℕ) : ℕ :=
  by
    classical
    exact Nat.nth isTerm n

/-- **Lai--Reinfeld conjectures for OEIS A385812.**

The LR numbers have natural density one half, contain arbitrarily long blocks
of consecutive integers, and every LR number is nonsquare. -/
theorem main :
    Tendsto
        (fun n : ℕ =>
          (({k : ℕ | 1 ≤ k ∧ k ≤ n ∧ isTerm k}.ncard : ℝ) / (n : ℝ)))
        atTop (nhds (1 / 2)) ∧
      (∀ L : ℕ, 0 < L → ∃ k : ℕ, ∀ j : ℕ, j < L → isTerm (k + j)) ∧
      ∀ n : ℕ, ¬ IsSquare (a n) := by
  sorry

end OMA.S_oeis_a385812
