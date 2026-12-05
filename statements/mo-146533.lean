import Mathlib

/-! # Local version of a slice (for a Lie group action)
https://mathoverflow.net/questions/146533 -/

namespace OMA.S_mo_146533

abbrev G := ℝ × ℝ
abbrev N := ℝ × ℝ
abbrev M := ℝ × N

/-- The second group parameter acts by a polynomial shear. -/
def shear (b : ℝ) (p : N) : N := (p.1, p.2 + b * p.1 ^ 2)

def act (g : G) (p : M) : M := (g.1 + p.1, shear g.2 p.2)

def S : Set M := {p | p.1 = 0}

/-- An example with a slice in the stated sense but no slice modeled on the
linear stabilizer representation on the normal space. The quotient by the
stabilizer is identified with `ℝ` by the first group coordinate. -/
theorem main :
    ContDiff ℝ ⊤ (fun z : G × M => act z.1 z.2) ∧
    (∀ p : M, act 0 p = p) ∧
    (∀ g h : G, ∀ p : M, act (g + h) p = act g (act h p)) ∧
    (∀ g : G, act g (0 : M) = 0 ↔ g.1 = 0) ∧
    (0 : M) ∈ S ∧
    (∀ g : G, g.1 = 0 → ∀ p ∈ S, act g p ∈ S) ∧
    (∀ g : G, (act g '' S ∩ S).Nonempty → g.1 = 0) ∧
    (∃ e : (ℝ × N) ≃ₜ M,
      (∀ t : ℝ, ∀ p : N, e (t, p) = act (t, 0) (0, p)) ∧
      ContDiff ℝ ⊤ e ∧ ContDiff ℝ ⊤ e.symm) ∧
    (∀ b : ℝ, fderiv ℝ (shear b) 0 = ContinuousLinearMap.id ℝ N) ∧
    ¬ (∃ W : Set M, IsOpen W ∧ (0 : M) ∈ W ∧
      ∀ p ∈ W, ∃ t : ℝ, ∃ v : M,
        (∀ b : ℝ, act (0, b) v = v) ∧ p = act (t, 0) v) := by
  sorry

end OMA.S_mo_146533
