import OMAReductions.R_oeis_a080262_R1
import Mathlib
/-!
# A080262, step `oeis-a080262.R1.H2`: perfect powers at distance two
* `H1`: `x` even. An even perfect power `a^b` (`b ≥ 2`) is divisible by `4`, so `x` and `x + 2`
  cannot both be perfect powers.
* `H2`: `x` odd and both `x`, `x + 2` squares: `c^2 - a^2 = 2` has no solution.
* `H3`: `x` odd, not both squares (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a080262_R1_H2_R1

open OMA.S_oeis_a080262

/-- Even `x`. -/
def H1 : Prop := ∀ x : ℕ, 27 ≤ x → Even x → IsPerfectPower x → ¬ IsPerfectPower (x + 2)

/-- Odd `x` with `x` and `x + 2` both squares. -/
def H2 : Prop := ∀ x : ℕ, 27 ≤ x → Odd x → IsSquare x → IsSquare (x + 2) →
  IsPerfectPower x → ¬ IsPerfectPower (x + 2)

/-- Odd `x`, not both squares. -/
def H3 : Prop := ∀ x : ℕ, 27 ≤ x → Odd x → ¬ (IsSquare x ∧ IsSquare (x + 2)) →
  IsPerfectPower x → ¬ IsPerfectPower (x + 2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a080262_R1.H2 := by
  intro h1 h2 h3 x hx hp
  rcases Nat.even_or_odd x with he | ho
  · exact h1 x hx he hp
  · by_cases hs : IsSquare x ∧ IsSquare (x + 2)
    · exact h2 x hx ho hs.1 hs.2 hp
    · exact h3 x hx ho hs hp

end OMA.R_oeis_a080262_R1_H2_R1
