import Mathlib

/-!
# Maximizing the least common multiple in the two-mass game

Source: https://mathoverflow.net/questions/10889
Credit: harryxo

The question proposes choosing two distinct integer masses strictly between L and M by
maximizing their least common multiple. The objective in the game is to make the common
copy-count threshold as large as possible while the total mass uniquely determines both
counts. Main states the affirmative answer to this proposed strategy for two masses.

Formalization notes:
* Masses are positive integers. The interval bounds can be taken to be natural numbers
  since any negative lower bound permits exactly the same positive masses as zero.
* A pair is ordered by increasing mass since exchanging the labels just swaps the counts.
* Each count ranges from zero through T, inclusive. Recovering both counts is injectivity
  of the total-mass function on the product of these two ranges.
* An LCM maximizer is asked to recover counts at every threshold achievable by any
  admissible pair. This expresses optimality in the common-threshold game.
-/

namespace OMA.S_mo_10889

/-- The two masses are distinct, positive, and strictly inside the allowed interval. -/
def Admissible (L M a b : ℕ) : Prop := L < a ∧ a < b ∧ b < M

/-- The total mass uniquely determines both counts when each is at most T. -/
def CanRecover (a b T : ℕ) : Prop :=
  Function.Injective (fun x : Fin (T + 1) × Fin (T + 1) => a * x.1.val + b * x.2.val)

theorem main : ∀ L M a b : ℕ, Admissible L M a b →
    (∀ c d : ℕ, Admissible L M c d → Nat.lcm c d ≤ Nat.lcm a b) →
    ∀ c d T : ℕ, Admissible L M c d → CanRecover c d T → CanRecover a b T := by
  sorry

end OMA.S_mo_10889
