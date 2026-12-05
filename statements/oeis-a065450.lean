import Mathlib

/-!
# A065450: Reachable squares of a knight on the first quadrant

Source: https://oeis.org/A065450
Source: https://oeis.org/A047883
Source: https://oeis.org/A047356
Credit: Ralf Stephan (conjecture), Clark Kimberling (distance shells)
Text credit: OEIS Foundation, CC BY-SA 4.0.

A047883 gives the size of each shortest-distance shell. The size increases
by seven at every step from the sixth shell onward. Each move changes square
colour, and a move followed by its reverse adds two to the length of a path.
The squares reachable in exactly n moves therefore combine the shell at n
with the squares already reachable in n - 2 moves.

The partial sum includes the first n + 1 terms of A047356, which starts
with 1, 3, 8, 10. The conjecture begins at n = 4.
-/

namespace OMA.S_oeis_a065450

def newSquares : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 9
  | 3 => 20
  | 4 => 27
  | n + 5 => 7 * (n + 5) - 3

def reachable : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => reachable n + newSquares (n + 2)

def residue (i : ℕ) : ℕ := 7 * (i / 2) + if i % 2 = 0 then 1 else 3

def partialSum (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), residue i

theorem main : ∀ n : ℕ, 3 < n → reachable n = partialSum n := by sorry

end OMA.S_oeis_a065450
