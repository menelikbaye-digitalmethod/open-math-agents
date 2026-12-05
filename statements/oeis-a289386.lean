import Mathlib

/-!
# The deal-one, skip-one shuffle on power-of-two decks

Source: https://oeis.org/A289386. The top position is zero. A fixed-width
binary word records a position with its least significant bit first.
On a deck of 2^(k+1) cards the even positions 2j are dealt first and end at
2^(k+1)−1−j, so their output is the complemented k-bit j followed by a high
one. The odd positions 2j+1 survive this pass in order and are dealt onto
the upper half, so their output is the k-bit result for j followed by zero.
-/
namespace OMA.S_oeis_a289386

def roundPos : List Bool → List Bool
  | [] => []
  | false :: w => w.map Bool.not ++ [true]
  | true :: w => roundPos w ++ [false]

def restores (k t : ℕ) := ∀ w : List Bool, w.length=k → roundPos^[t] w=w

/-- Characterize all restoring times and prove the conjectured strict
inequality for decks of unbounded size. -/
theorem main :
    (∀ k t : ℕ, 0 < k → (restores k t ↔ 2*Nat.lcmUpto ((k+1)/2) ∣ t)) ∧
    (∀ M : ℕ, ∃ k ≥ M, ∃ t : ℕ, 0<t ∧ t<2^k ∧ restores k t) := by
  sorry

end OMA.S_oeis_a289386
