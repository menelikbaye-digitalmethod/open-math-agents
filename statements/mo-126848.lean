import Mathlib

/-!
# Quadratic congruential generators modulo two
The question asks for the mean eventual period when the three quadratic
coefficients and the initial state are uniform. For modulus 2 there are 16
choices; four have eventual period 2 and the remaining 12 have period 1.
This counts the period-2 choices and verifies that every orbit has reached
its eventual cycle after one step. Consequently the mean period is 5/4.

Source: https://mathoverflow.net/questions/126848
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_126848

abbrev Params := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

def step (p : Params) (x : ZMod 2) : ZMod 2 := p.1+p.2.1*x+p.2.2.1*x^2

theorem main : (∀ p : Params, step p (step p (step p p.2.2.2)) = step p p.2.2.2) ∧
    ((Finset.univ : Finset Params).filter fun p =>
      step p (step p p.2.2.2) = p.2.2.2 ∧ step p p.2.2.2 ≠ p.2.2.2).card = 4 := by sorry

end OMA.S_mo_126848