import Mathlib

/-! Source: https://mathoverflow.net/questions/461163 -/

namespace OMA.S_mo_461163

def robustScalar (a b c : ℝ) : Prop :=
  ∃ p : ℝ, 0 < p ∧ ∀ d : ℝ, |d| ≤ 1 → 2 * (a + b * d * c) * p < 0

def blockScalar (a b c : ℝ) : Prop :=
  ∃ p : ℝ, 0 < p ∧ ∀ x y : ℝ, 2 * a * p * x ^ 2 + 2 * p * b * x * y - c ^ 2 * y ^ 2 ≤ 0

def contraction (D : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ x y : ℝ, (D 0 0 * x + D 0 1 * y) ^ 2 + (D 1 0 * x + D 1 1 * y) ^ 2 ≤ x ^ 2 + y ^ 2

/-- The stated semidefinite condition fails to imply robust stability in one state dimension, and diagonal uncertainty can be strictly easier than unrestricted uncertainty. -/
theorem main : (∃ a b c : ℝ, blockScalar a b c ∧ ¬ robustScalar a b c) ∧
  (∃ a : ℝ, (∃ p : ℝ, 0 < p ∧
     ∀ D : Matrix (Fin 2) (Fin 2) ℝ, contraction D → D 0 1 = 0 → D 1 0 = 0 →
       2 * (a + D 0 1) * p < 0) ∧
    ¬ (∃ p : ℝ, 0 < p ∧ ∀ D : Matrix (Fin 2) (Fin 2) ℝ, contraction D →
       2 * (a + D 0 1) * p < 0)) := by sorry

end OMA.S_mo_461163
