import Mathlib

/-! Source: https://mathoverflow.net/questions/257283 -/

namespace OMA.S_mo_257283

noncomputable def outputNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ∑ i, ‖(A.mulVec (WithLp.ofLp x)) i‖

/-- The values of the output 1-norm on the input 2-ball fill an interval.
Thus minimizing the absolute deviation from any target (c) is exactly the
one-variable convex problem of minimizing (|t-c|) over this interval.
Its upper endpoint is (b) times the induced 2-to-1 operator norm. -/
theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (b : ℝ), 0 ≤ b →
    ∃ x₀ : EuclideanSpace ℂ (Fin n), ‖x₀‖ ≤ b ∧
      outputNorm A '' {x | ‖x‖ ≤ b} = Set.Icc 0 (outputNorm A x₀) := by sorry

end OMA.S_mo_257283
