import Mathlib

/-!
# A267442: Center column of Rule 129

Source: https://oeis.org/A267442
Credit: Robert Price (sequence), R. J. Mathar (conjecture), Clark Kimberling (A043545)
Text credit: OEIS Foundation, CC BY-SA 4.0.

The automaton starts with a single on cell at the origin. The sequence starts
at time zero. For every positive time its center cell is conjectured to equal
A043545, the indicator that the binary digits are not all equal. For positive
integers this means that the integer is not one less than a power of two.
-/

namespace OMA.S_oeis_a267442

/-- Rule 129 turns a cell on exactly when the three input cells agree. -/
def rule129 (left center right : Bool) : Bool :=
  (left == center) && (center == right)

/-- The state at time `n` and position `x` from a single live cell at zero. -/
def cell (rule : Bool → Bool → Bool → Bool) : ℕ → ℤ → Bool
  | 0, x => x == 0
  | n + 1, x => rule (cell rule n (x - 1)) (cell rule n x) (cell rule n (x + 1))

theorem main : ∀ n : ℕ, 0 < n →
    (cell rule129 n 0 = false ↔ ∃ k : ℕ, n + 1 = 2 ^ k) := by sorry

end OMA.S_oeis_a267442
