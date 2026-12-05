import OMAReductions.R_oeis_a375580_R1

-- Reduction oeis-a375580.R1.H2.R1 of step oeis-a375580.R1.H2.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- H1 is the finite part p ≤ 3000; H2 is the open tail p > 3000.
-- Search (kit/search/batch4.py): every prime 176 < p ≤ 3000 in the step's classes has a cube partition x+y+z = p.

namespace OMA.R_oeis_a375580_R1_H2_R1

open OMA.S_oeis_a375580

/-- Finite part: the step for `p ≤ 3000`. -/
def H1 : Prop := ∀ p : ℕ, p ≤ 3000 → p.Prime → 176 < p → p % 24 = 11 → (¬ IsSquare (p : ZMod 5) ∨ ¬ IsSquare (p : ZMod 11)) → IsSquare (p : ZMod 53) → 0 < a p

/-- Open tail: the step for `p > 3000`. -/
def H2 : Prop := ∀ p : ℕ, 3000 < p → p.Prime → 176 < p → p % 24 = 11 → (¬ IsSquare (p : ZMod 5) ∨ ¬ IsSquare (p : ZMod 11)) → IsSquare (p : ZMod 53) → 0 < a p

theorem main : H1 → H2 → OMA.R_oeis_a375580_R1.H2 := by
  intro h1 h2 p
  by_cases h : p ≤ 3000
  · exact h1 p h
  · exact h2 p (by omega)

end OMA.R_oeis_a375580_R1_H2_R1
