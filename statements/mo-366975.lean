import Mathlib

/-! # On thinking of spacetime as a local Scott domain
Source: https://mathoverflow.net/questions/366975 -/

namespace OMA.S_mo_366975

abbrev Minkowski := ℝ × ℝ × ℝ

def causal (p q : Minkowski) : Prop :=
  p.1 ≤ q.1 ∧ (q.2.1 - p.2.1)^2 + (q.2.2 - p.2.2)^2 ≤ (q.1 - p.1)^2

/-- In three-dimensional Minkowski spacetime, even locally the causal order
fails the bounded-join requirement of a Scott domain. -/
theorem main : ∀ U : Set Minkowski, U ∈ nhds (0 : Minkowski) →
    ∃ p ∈ U, ∃ q ∈ U, (∃ r ∈ U, causal p r ∧ causal q r) ∧
      ¬ ∃ j ∈ U, causal p j ∧ causal q j ∧
        ∀ r ∈ U, causal p r → causal q r → causal j r := by sorry

end OMA.S_mo_366975
