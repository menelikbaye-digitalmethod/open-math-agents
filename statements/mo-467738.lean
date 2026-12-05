import Mathlib

/-! Source: https://mathoverflow.net/questions/467738 -/

namespace OMA.S_mo_467738

open Set

def residualDefect (D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    (x v : ℝ → ℝ) (t : ℝ) : ℝ :=
  D (x t, t) (v t, 1)

def horizontalSlope (D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)) (x t : ℝ) : ℝ :=
  D (x, t) (1, 0)

/-- The differentiated algebraic equation preserves residuals, and a lower bound on the horizontal derivative gives an explicit error bound for a trajectory with a bounded residual defect. -/
theorem main : ∀ (F : ℝ × ℝ → ℝ) (D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)),
    (∀ p, HasFDerivAt F (D p) p) →
    ∀ (x v y w : ℝ → ℝ) (T ε m : ℝ),
      0 ≤ T → 0 ≤ ε → 0 < m →
      (∀ t ∈ Icc 0 T, HasDerivAt x (v t) t) →
      (∀ t ∈ Icc 0 T, HasDerivAt y (w t) t) →
      (∀ t ∈ Icc 0 T, residualDefect D x v t = 0) →
      (∀ t ∈ Icc 0 T, |residualDefect D y w t| ≤ ε) →
      (∀ z ∈ uIcc (x T) (y T), m ≤ |horizontalSlope D z T|) →
      m * |y T - x T| ≤ |F (y 0, 0) - F (x 0, 0)| + ε * T := by sorry

end OMA.S_mo_467738
