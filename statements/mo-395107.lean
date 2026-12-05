import Mathlib
/-! # Is every compactly embedded Banach subspace of distributions contained in a negative Hölder space?
https://mathoverflow.net/questions/395107

Real tempered distributions on the line, with the global inhomogeneous test-function characterization of negative Hölder regularity. We leave the C^r bound M on the reference test explicit rather than normalizing it to one.
-/
namespace OMA.S_mo_395107
abbrev Test := SchwartzMap ℝ ℝ
abbrev Dist := Test →L[ℝ] ℝ
def NegHolder (a : ℝ) (u : Dist) : Prop :=
  ∃ r : ℕ, a < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (p q : Test) (x s M : ℝ), 0 < s → s ≤ 1 →
    Function.support p ⊆ Set.Icc (-1) 1 →
    (∀ k ≤ r, ∀ y : ℝ, ‖iteratedDeriv k p y‖ ≤ M) →
    (∀ y, q y = (s⁻¹) * p ((y-x)/s)) → |u q| ≤ C * M * s ^ (-a)
theorem main : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (i : B →L[ℝ] Dist), Function.Injective i → IsCompactOperator i →
    ∃ a : ℝ, 0 < a ∧ ∀ b, NegHolder a (i b) := by sorry
end OMA.S_mo_395107
