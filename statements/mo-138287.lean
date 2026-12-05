import Mathlib

/-!
# A three-step weighted sequence on the two-vertex graph
For the question's graph of two adjacent vertices with weights a and b,
a valid three-vertex sequence must alternate. Its total weight is at most
max(2a+b,a+2b), and either ordering attains one of these values. Dividing
by 3 gives the corresponding bound for the average.

Source: https://mathoverflow.net/questions/138287
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_138287

def weight (a b : ℝ) (v : Bool) : ℝ := if v then a else b

theorem main : ∀ (a b : ℝ) (u v w : Bool), u ≠ v → v ≠ w →
    weight a b u + weight a b v + weight a b w ≤ max (2*a+b) (a+2*b) := by sorry

end OMA.S_mo_138287