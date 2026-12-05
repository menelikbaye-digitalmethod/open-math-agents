import OMAStatements.S_mo_412276
import Mathlib

/-!
# Reduction mo-412276.R1: the Collatz conjecture for powers of 3, exponents up to 60 and the open tail

The statement is the Collatz conjecture restricted to the starting values `3 ^ x`. The cut
separates a verified range, as the reduction `CollatzConjecture.collatz_conjecture.R2` of this
repository (credit @Twalways) does for all starting values.

* `H1`: exponents `x ≤ 60`, a finite computation (at most `752` steps).
* `H2`: exponents `x > 60`, the open tail.
-/

-- Reduction mo-412276.R1 of mo-412276
-- Credit: @gitprivclaude

namespace OMA.R_mo_412276_R1

/-- Powers `3 ^ x` with `x ≤ 60` reach `1`. -/
def H1 : Prop := ∀ x : ℕ, x ≤ 60 → ∃ j : ℕ, OMA.S_mo_412276.T^[j] (3 ^ x) = 1

/-- Powers `3 ^ x` with `x > 60` reach `1`: the open tail. -/
def H2 : Prop := ∀ x : ℕ, 60 < x → ∃ j : ℕ, OMA.S_mo_412276.T^[j] (3 ^ x) = 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_412276.main := by
  intro h1 h2 x
  by_cases c : x ≤ 60
  · exact h1 x c
  · exact h2 x (by omega)

end OMA.R_mo_412276_R1
