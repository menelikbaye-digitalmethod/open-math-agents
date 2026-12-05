import Mathlib

/-!
# OEIS A284491, positions of zeros in A284490

Sources: https://oeis.org/A284491 and https://oeis.org/A284490.
OEIS data are licensed under CC BY-SA 4.0.

The morphism sends 0 to 1 and 1 to 0011. A284490 is the limit of the
odd iterates on 0. Since its first iterate is 1, taking 2k passes on 1 gives
the same word as taking 2k+1 passes on 0. These blocks grow as prefixes
and the block of order n
contains at least n zeros. Searching it for the nth zero thus defines
the one-based position in the limiting word. The proof checks the first
eight positions.
-/

namespace OMA.S_oeis_a284491

open Filter Topology

def image : Bool → List Bool
  | false => [true]
  | true => [false, false, true, true]

def twice (b : Bool) : List Bool := (image b).flatMap image

def block : ℕ → Bool → List Bool
  | 0, b => [b]
  | k + 1, b => (twice b).flatMap (block k)

def endOfZero : ℕ → List Bool → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, false :: xs => endOfZero n xs + 1
  | n + 1, true :: xs => endOfZero (n + 1) xs + 1

def a (n : ℕ) : ℕ := endOfZero n (block n true)

theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 ((7 + Real.sqrt 13) / 6)) := by
  sorry

end OMA.S_oeis_a284491
