import Mathlib

/-!
# OEIS A111081: Lengths of alternating Kolakoski generations

Source: https://oeis.org/A111081

Read the letters of a generation as run lengths. Alternate the new
letters 1 and 2, starting with the opposite of the previous final letter.
Source generation one is the singleton word 1.
-/

namespace OMA.S_oeis_a111081

def expand (letter : ℕ) : List ℕ → List ℕ
  | [] => []
  | run :: rest => List.replicate run letter ++ expand (3 - letter) rest

def generation : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let previous := generation k
    expand (3 - previous.reverse.headD 1) previous

theorem main :
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto
      (fun k : ℕ => (generation k).length / (c * (3 / 2 : ℝ) ^ (k + 1)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a111081

