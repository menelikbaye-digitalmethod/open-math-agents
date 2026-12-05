import Mathlib

/-!
# Three parallelograms cover the planar simplex
MathOverflow question 212890 asks for finite covers of a simplex by
parallelotopes. We give an explicit cover in dimension 2, which the question
identifies as a straightforward case. The theorem does not claim an optimal
covering count or address higher dimensions.

Source: https://mathoverflow.net/questions/212890
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_212890

def triangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}
def p0 : Set (ℝ × ℝ) := {p | ∃ s ∈ Set.Icc (0:ℝ) 1, ∃ t ∈ Set.Icc (0:ℝ) 1, p = (s/2,t/2)}
def p1 : Set (ℝ × ℝ) := {p | ∃ s ∈ Set.Icc (0:ℝ) 1, ∃ t ∈ Set.Icc (0:ℝ) 1, p = (1-(s+t)/2,t/2)}
def p2 : Set (ℝ × ℝ) := {p | ∃ s ∈ Set.Icc (0:ℝ) 1, ∃ t ∈ Set.Icc (0:ℝ) 1, p = (s/2,1-(s+t)/2)}

theorem main : triangle = p0 ∪ p1 ∪ p2 := by sorry

end OMA.S_mo_212890