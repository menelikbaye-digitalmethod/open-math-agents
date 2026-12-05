import Mathlib

/-! Source: https://mathoverflow.net/questions/96275 -/

namespace OMA.S_mo_96275

open scoped InnerProductSpace

universe u v

def isEigenvalue {E : Type u} [AddCommGroup E] [Module ℝ E] (A : E →ₗ[ℝ] E) (r : ℝ) : Prop :=
  ∃ x : E, x ≠ 0 ∧ A x = r • x

/-- The least eigenvalue of an equitable quotient is the least eigenvalue of the symmetric graph operator exactly when the orthogonal complement of the cell-constant space has no smaller eigenvalue. -/
theorem main : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Type v) [AddCommGroup F] [Module ℝ F]
    (A : E →ₗ[ℝ] E) (B : F →ₗ[ℝ] F) (i : F →ₗ[ℝ] E),
  A.IsSymmetric → Function.Injective i → A.comp i = i.comp B →
  ∀ r : ℝ, isEigenvalue B r → (∀ s, isEigenvalue B s → r ≤ s) →
    ((isEigenvalue A r ∧ ∀ s, isEigenvalue A s → r ≤ s) ↔
      ∀ (s : ℝ) (x : E), x ∈ i.rangeᗮ → x ≠ 0 → A x = s • x → r ≤ s) := by sorry

end OMA.S_mo_96275
