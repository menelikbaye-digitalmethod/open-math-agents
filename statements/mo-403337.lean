import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat

/-!
# Ramanujan-type inequality for primes of the form `⌊n ^ c⌋`

Source: https://mathoverflow.net/questions/403337, equation (1) and the question below it.
Credit: @Nascozz

As in Ramanujan's original inequality, the interval in question is interpreted as a tail in
`x`, with threshold allowed to depend on the fixed exponent `c`. The count is of distinct prime
values, as for the ordinary prime-counting function.

For `0 < c ≤ 1`, the floor-power sequence starts at 1 and skips no positive
integer. The count is therefore the ordinary prime count up to `⌊(⌊x⌋ ^ c)⌋`.
-/

namespace OMA.S_mo_403337

noncomputable def primeCountFloorPowers (c x : ℝ) : ℕ :=
  let values := (Finset.Icc 1 (Nat.floor x)).image (fun n : ℕ => Nat.floor ((n : ℝ) ^ c))
  (values.filter Nat.Prime).card

theorem main :
    ∀ c : ℝ, 0 < c → c < 1 →
      ∃ X : ℝ, 1 < X ∧ ∀ x : ℝ, X ≤ x →
        (primeCountFloorPowers c x : ℝ) ^ 2 <
          c * (Real.exp 1 * x / Real.log x) *
            (primeCountFloorPowers c (x / Real.exp 1) : ℝ) := by
  sorry

end OMA.S_mo_403337
