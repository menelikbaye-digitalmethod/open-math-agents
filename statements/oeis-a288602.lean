import Mathlib

/-!
# OEIS A288602, positions of ones in A288600

Sources: https://oeis.org/A288602 and https://oeis.org/A288600.
OEIS data are licensed under CC BY-SA 4.0.

Starting at 00, each pass scans the current word from the left and replaces
nonoverlapping pairs. The rules are 00 to 0101, 10 to 1001.
Unmatched letters are copied. A288600 is the limiting word of these passes.
Positions of ones and their occurrences are counted starting at 1.
The nth position in the limit is the eventual nth position in the finite
iterates. The conjecture asserts both the displayed limit and the strict
bounds for every positive index. The proof file checks the first eight
positions from the original word and refutes one strict bound.
-/

namespace OMA.S_oeis_a288602

open Filter Topology

def step : List Bool → List Bool
  | false :: false :: xs => false :: true :: false :: true :: step xs
  | true :: false :: xs => true :: false :: false :: true :: step xs
  | b :: xs => b :: step xs
  | [] => []

def word : ℕ → List Bool
  | 0 => [false, false]
  | t + 1 => step (word t)

def places (b : Bool) : ℕ → List Bool → List ℕ
  | _, [] => []
  | p, c :: cs =>
    if c = b then p :: places b (p + 1) cs else places b (p + 1) cs

def isPosition (n p : ℕ) : Prop :=
  ∀ᶠ t : ℕ in atTop, (places true 1 (word t))[n - 1]? = some p

theorem main : ∃ a : ℕ → ℕ,
    (∀ n, 1 ≤ n → isPosition n (a n)) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (2)) ∧
    (∀ n : ℕ, 1 ≤ n → -1/2 < (2) - (a n : ℝ) / n ∧
      (2) - (a n : ℝ) / n < 1) := by
  sorry

end OMA.S_oeis_a288602
