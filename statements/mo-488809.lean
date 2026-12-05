import Mathlib

namespace OMA.S_mo_488809

open scoped Affine

/-- The three vertices are equidistant from their circumcenter. -/
def IsCircumcenter (u a b c : ℂ) : Prop :=
  dist a u = dist b u ∧ dist a u = dist c u

/-- The point other than the origin on the two circles through the origin
with centers `u` and `v`. -/
def IsSecondIntersection (x u v : ℂ) : Prop :=
  x ≠ 0 ∧ dist x u = dist 0 u ∧ dist x v = dist 0 v

/-- The determinant of two direction vectors in the Euclidean plane. -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- MathOverflow 488809, identified in the question with Theorem 1.4 of
Nguyen Ngoc Giang and Le Viet An (2018). Take the original center as the
origin of the complex plane and number the six points starting at zero.
The three opposite-center lines meet at a finite point in the generic case
where each line is defined and at least two directions are nonparallel. -/
theorem main :
    ∀ (A : Fin 6 → ℂ) (r : ℝ) (x₂₃ x₄₅ x₆₁ o₁ o₂ o₃ o₄ o₅ o₆ : ℂ),
    Function.Injective A → 0 < r → (∀ i, ‖A i‖ = r) →
    IsCircumcenter o₁ 0 (A 0) (A 1) →
    IsCircumcenter o₃ 0 (A 2) (A 3) →
    IsCircumcenter o₅ 0 (A 4) (A 5) →
    IsSecondIntersection x₂₃ o₁ o₃ →
    IsSecondIntersection x₄₅ o₃ o₅ →
    IsSecondIntersection x₆₁ o₅ o₁ →
    IsCircumcenter o₂ (A 1) (A 2) x₂₃ →
    IsCircumcenter o₄ (A 3) (A 4) x₄₅ →
    IsCircumcenter o₆ (A 5) (A 0) x₆₁ →
    o₁ ≠ o₄ → o₂ ≠ o₅ → o₃ ≠ o₆ →
    (cross (o₄ - o₁) (o₅ - o₂) ≠ 0 ∨ cross (o₅ - o₂) (o₆ - o₃) ≠ 0 ∨
      cross (o₆ - o₃) (o₄ - o₁) ≠ 0) →
    ∃ p : ℂ, p ∈ line[ℝ, o₁, o₄] ∧ p ∈ line[ℝ, o₂, o₅] ∧ p ∈ line[ℝ, o₃, o₆] := by
  sorry

end OMA.S_mo_488809
