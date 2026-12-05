import Mathlib

namespace OMA.S_oeis_a337097

/-- The sum of len consecutive odd numbers starting at 2*start+1. -/
def blockSum (start len : ℕ) : ℕ := len * (2 * start + len)

/-- Choose the shortest unused block. At a fixed start its sum increases
strictly with its length, so this gives the smallest unused sum. -/
noncomputable def nextLength (start : ℕ) (used : List ℕ) : ℕ :=
  sInf {len | 2 ≤ len ∧ blockSum start len ∉ used}

/-- Number of odds consumed and the sums chosen so far, after n blocks. -/
noncomputable def state : ℕ → ℕ × List ℕ
  | 0 => (0, [])
  | n + 1 =>
      let (start, used) := state n
      let len := nextLength start used
      (start + len, blockSum start len :: used)

/-- The greedy distinct-sum construction of A337097 extends indefinitely
and the resulting successive blocks consume every positive odd number. -/
theorem main :
    (∀ n, 2 ≤ nextLength (state n).1 (state n).2 ∧
      blockSum (state n).1 (nextLength (state n).1 (state n).2) ∉ (state n).2) ∧
    ∀ i : ℕ, ∃ n, (state n).1 ≤ i ∧ i < (state (n + 1)).1 := by
  sorry

end OMA.S_oeis_a337097
