import OMAReductions.R_oeis_a223734_R1
import Mathlib
/-!
# A223734, step `oeis-a223734.R1.H3`: local obstructions for primitive three-square sums
* `H1`: `n ≡ 7 (mod 8)` (not a sum of three squares) or `4 ∣ n` (then all three squares are even, so
  no representation is primitive): `n` has no primitive representation at all.
* `H2`: the remaining `n > 6000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a223734_R1_H3_R1

open OMA.S_oeis_a223734

/-- Locally obstructed `n`. -/
def H1 : Prop := ∀ n : ℕ, 6000 < n → (n % 8 = 7 ∨ n % 4 = 0) → ¬ IsTerm n

/-- The remaining `n`. -/
def H2 : Prop := ∀ n : ℕ, 6000 < n → n % 8 ≠ 7 → n % 4 ≠ 0 → ¬ IsTerm n

theorem main : H1 → H2 → OMA.R_oeis_a223734_R1.H3 := by
  intro h1 h2 n hn
  by_cases c : n % 8 = 7 ∨ n % 4 = 0
  · exact h1 n hn c
  · push_neg at c
    exact h2 n hn c.1 c.2

end OMA.R_oeis_a223734_R1_H3_R1
