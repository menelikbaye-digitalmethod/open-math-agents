import Mathlib.Data.Finset.Basic

/-!
# Algorithm on winning strategy of Winner (Simplified card game)

Source: https://mathoverflow.net/questions/86884
Credit: @yhay81

The question defines a two-player card game. A situation `w(i, A, B)` is received by the
player to move: `i` is the card on the table (`0` for an empty table), `A` is the hand of the
player to move and `B` the hand of the other player (both hands are known to both players).
If `B` is empty, the player to move has lost (the other player got rid of all cards).
Otherwise the player to move either passes, handing `w(0, B, A)` to the other player, or plays
a card `j ∈ A` with `j > i`, handing `w(j, B, A - {j})` to the other player.

Passing back and forth can go on forever, so a forced win is a win reached in finitely many
moves. `wins k i A B` says that the player to move in `w(i, A, B)` can force a win within
`k` moves, and `loses k i A B` that the other player can force a win within `k` moves
(every line of play ends with the player to move losing within `k` moves).

The claim stated here is from a comment on the answer: if `A` holds `1, 2, 3` and `B`
holds `1, 2, 4` and the game starts at `w(0, {1,2,3}, {1,2,4})` with `A` to move, then `A` can
win by playing `2`, but loses if he plays `3`. That is: after `A` plays `2` the other player
is forced to lose, and after `A` plays `3` the other player can force a win.

Not stated here: the question's request for a best strategy or an efficient algorithm for
general hands, and the other claims in the comments (whether passing is ever better than
playing a card).
-/

namespace OMA.S_mo_86884

mutual

/-- `wins k i A B`: the player to move in `w(i, A, B)` can force a win within `k` moves. -/
def wins : ℕ → ℕ → Finset ℕ → Finset ℕ → Bool
  | 0, _, _, _ => false
  | k + 1, i, A, B =>
      decide (B ≠ ∅) &&
        (loses k 0 B A || decide (∃ j ∈ A, i < j ∧ loses k j B (A.erase j) = true))

/-- `loses k i A B`: the player to move in `w(i, A, B)` has lost, or every move hands the
other player a situation that the other player can win within `k - 1` further moves. -/
def loses : ℕ → ℕ → Finset ℕ → Finset ℕ → Bool
  | 0, _, _, B => decide (B = ∅)
  | k + 1, i, A, B =>
      decide (B = ∅) ||
        (wins k 0 B A && decide (∀ j ∈ A, i < j → wins k j B (A.erase j) = true))

end

/-- With hands `{1,2,3}` (to move) and `{1,2,4}` at an empty table: after playing `2` the
other player is forced to lose, and after playing `3` the other player can force a win. -/
theorem main :
    (∃ k, loses k 2 {1, 2, 4} {1, 3} = true) ∧ (∃ k, wins k 3 {1, 2, 4} {1, 2} = true) := by
  sorry

end OMA.S_mo_86884
