import Mathlib

/-!
# Nondegenerate linear maps functorially associated to algebras

A concrete counterexample to the proposed functorial assignment, using the dual
numbers over `ℚ`, with the algebra automorphism `ε ↦ 2ε`.
Source: https://mathoverflow.net/questions/334001
-/
namespace OMA.S_mo_334001

def dualMul (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

def scaleEps (x : ℚ × ℚ) : ℚ × ℚ := (x.1, 2 * x.2)

theorem main :
    ¬ ∃ s : (ℚ × ℚ) → ℚ,
      (∀ x y, s (x + y) = s x + s y) ∧
      (∀ (c : ℚ) x, s (c • x) = c * s x) ∧
      (∀ x, s (scaleEps x) = s x) ∧
      (∀ x, (∀ a, s (dualMul x a) = 0) → x = (0, 0)) := by
  sorry
end OMA.S_mo_334001
