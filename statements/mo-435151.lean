import Mathlib

/-! Source: https://mathoverflow.net/questions/435151 -/

namespace OMA.S_mo_435151

open scoped BigOperators

/-- The maximum closed-hemisphere problem is a finite maximum over
subsets. Feasibility of each subset is decided by linear constraints
with one normal coordinate fixed to 1 or -1. -/
theorem main :
    ∀ (k n : ℕ) (x : Fin n → Fin (k + 1) → ℝ)
      (S : Finset (Fin n)),
      (∃ u : Fin (k + 1) → ℝ, (∑ j, u j ^ 2) = 1 ∧
        ∀ i ∈ S, 0 ≤ ∑ j, u j * x i j) ↔
      ∃ (j : Fin (k + 1)) (v : Fin (k + 1) → ℝ),
        (v j = 1 ∨ v j = -1) ∧ ∀ i ∈ S, 0 ≤ ∑ l, v l * x i l := by sorry

end OMA.S_mo_435151
