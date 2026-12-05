import Mathlib

/-!
# Surjectivity of the halving Recamán walk

Source: https://oeis.org/A400940
Conjecture: Zlatko Damijanić

The source sequence is A400939. Its first term 1 has index 1,
so the history after k transitions ends at index k + 1.
-/

namespace OMA.S_oeis_a400940

open Function
open scoped Classical

def history : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let seen := history k
    let p := seen.headD 1
    let q := if p % 2 = 0 ∧ p / 2 ∉ seen then p / 2 else p + (k + 2)
    q :: seen

theorem main : ∀ m : ℕ, 0 < m → ∃ k : ℕ, (history k).headD 1 = m := by
  sorry

end OMA.S_oeis_a400940
