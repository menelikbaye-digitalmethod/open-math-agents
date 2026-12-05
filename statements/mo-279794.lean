import Mathlib

/-!
# Conditional probability that a simple random walk does not revisit the origin

Source: https://mathoverflow.net/questions/279794
Credit: @artnoage

The source considers a 1D simple random walk on the integers, started at the origin, with steps
+1 or -1 (each with probability 1/2, so that conditionally on the endpoint all admissible step
sequences are equally likely). Conditional on the walk being at the point `N` at time `T`, it asks
for (an approximation of) the probability that the walk never returned to the origin at any time
`1, ..., T`.

Modelling choices:
* A walk of `T` steps is a vector of `T` booleans (`true` = step +1, `false` = step -1); all
  `2^T` walks are equally likely, so a probability is a ratio of numbers of walks.
* `pos w k` is the position after `k` steps; `NoReturn w` says the position is nonzero at all
  times `1, ..., length`.
* The statement gives the exact value of the conditional probability: it equals `|N| / T`
  (for every integer `N` such that some walk of `T` steps ends at `N`, so that the condition has
  positive probability).
-/

namespace OMA.S_mo_279794

def step (b : Bool) : ℤ := if b then 1 else -1

def pos (w : List Bool) (k : ℕ) : ℤ := ((w.take k).map step).sum

def NoReturn (w : List Bool) : Prop := ∀ k, 0 < k → k ≤ w.length → pos w k ≠ 0

theorem main : ∀ (T : ℕ) (N : ℤ), 0 < T →
    0 < Nat.card {w : List.Vector Bool T // pos w.toList T = N} →
    (Nat.card {w : List.Vector Bool T // pos w.toList T = N ∧ NoReturn w.toList} : ℚ) /
      (Nat.card {w : List.Vector Bool T // pos w.toList T = N} : ℚ) = (|N| : ℚ) / (T : ℚ) := by
  sorry

end OMA.S_mo_279794
