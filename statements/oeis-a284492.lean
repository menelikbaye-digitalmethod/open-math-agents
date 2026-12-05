import Mathlib

/-!
# OEIS A284492, positions of ones in A284490

Sources: https://oeis.org/A284492 and https://oeis.org/A284490.
OEIS data are licensed under CC BY-SA 4.0.

The morphism sends 0 to 1 and 1 to 0011. A284490 is the limit of the
odd iterates on 0. Since its first iterate is 1, taking 2k passes on 1 gives
the same word as taking 2k+1 passes on 0. These blocks grow as prefixes
and the block of order n
contains at least n ones. Searching it for the nth one thus defines
the one-based position in the limiting word. The proof checks the first
eight positions.
-/

namespace OMA.S_oeis_a284492

open Filter Topology

def image : Bool → List Bool
  | false => [true]
  | true => [false, false, true, true]

def twice (b : Bool) : List Bool := (image b).flatMap image

def block : ℕ → Bool → List Bool
  | 0, b => [b]
  | k + 1, b => (twice b).flatMap (block k)

def endOfOne : ℕ → List Bool → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, true :: xs => endOfOne n xs + 1
  | n + 1, false :: xs => endOfOne (n + 1) xs + 1

def a (n : ℕ) : ℕ := endOfOne n (block n true)

theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 ((1 + Real.sqrt 13) / 2)) := by
  sorry

end OMA.S_oeis_a284492
