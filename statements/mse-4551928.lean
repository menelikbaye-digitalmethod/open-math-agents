import Mathlib

/-!
# The same order type groups

Source: https://math.stackexchange.com/questions/4551928
Credit: @JeremyDevs

Question (Math StackExchange 4551928, 2022). Let `G` be a finite group and `n` a natural
number; put `L_n(G) = |{g ∈ G : g^n = 1}|`. Two finite groups `G_1` and `G_2` are of the same
order type iff `L_n(G_1) = L_n(G_2)` for all `n`. Thompson's Problem (1987): suppose `G_1` and
`G_2` are two finite groups of the same order type; if `G_1` is solvable, is it true that `G_2`
is also necessarily solvable? (Known for nilpotent and supersolvable `G_1` and when the prime
graph is disconnected; the asker asks about the remaining case.)

`main` states the affirmative answer to Thompson's problem.

Conventions:
* `L_n(G)` is `Nat.card {g : G // g ^ n = 1}`, for all natural `n` (for `n = 0` this is `|G|`,
  which the same-order-type condition implies anyway).
-/

namespace OMA.S_mse_4551928

/-- Thompson's problem: a finite group of the same order type as a finite solvable group is
solvable. -/
theorem main : ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
    (∀ n : ℕ, Nat.card {g : G // g ^ n = 1} = Nat.card {h : H // h ^ n = 1}) →
    Group.IsSolvable G → Group.IsSolvable H := by
  sorry

end OMA.S_mse_4551928
