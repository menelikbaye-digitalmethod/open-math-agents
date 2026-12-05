import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Parity

/-!
# OEIS A347637: impartial pebbling on the complete graph K₄

Source: https://oeis.org/A347637
Original conjecture: Barker et al., Conjecture 3,
https://cs.uwaterloo.ca/journals/JIS/VOL27/Wong/wong43.pdf
Credit: @OriRune

For each odd `k ≥ 3` there is no positive total number of pebbles for
which every position is a next-player win in the `(k + 1 : k)` game.
-/

namespace OMA.S_oeis_a347637

open scoped BigOperators

abbrev Position := Fin 4 → ℕ

/-- The result of a move from `i` to `j`, used only for legal moves. -/
def move (k : ℕ) (c : Position) (i j : Fin 4) : Position :=
  fun v => if v = i then c v - (k + 1) else if v = j then c v + k else c v

/-- Test whether a legal move leads to a position losing for the next player. -/
def winsWithFuel (k : ℕ) : ℕ → Position → Bool
  | 0, _ => false
  | fuel + 1, c =>
    (List.finRange 4).any fun i => (List.finRange 4).any fun j =>
      decide (i ≠ j ∧ k + 1 ≤ c i) && !(winsWithFuel k fuel (move k c i j))

/-- Every legal move reduces the total by one, so the total suffices as fuel. -/
def nextWins (k : ℕ) (c : Position) : Bool :=
  winsWithFuel k (∑ i, c i) c

theorem main :
    ∀ k : ℕ, Odd k → 3 ≤ k → ∀ m : ℕ, 0 < m →
      ∃ c : Position, (∑ i, c i) = m ∧ nextWins k c = false := by
  sorry

end OMA.S_oeis_a347637
