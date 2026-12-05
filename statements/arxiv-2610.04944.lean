import Mathlib

/-!
# Estimates for the nonconvex chain potential

Qihao Zhou, *Near-Optimal Complexity of Finite-Sum
Nonconvex-Strongly-Concave Minimax Optimization*, Appendix A.1,
the scalar potential in (20) and its derivative and size estimates.
https://arxiv.org/abs/2610.04944

The scalar potential is nonnegative and vanishes at 1. Its initial value
is at most 10, its derivative vanishes at 0 and 1, and its second
derivative has absolute value at most 360 everywhere.
-/

namespace OMA.S_arxiv_2610_04944

noncomputable def potential (t : ℝ) : ℝ :=
  120 * ∫ u : ℝ in 1..t, u ^ 2 * (u - 1) / (1 + u ^ 2)

theorem main :
    potential 1 = 0 ∧ potential 0 ≤ 10 ∧ deriv potential 0 = 0 ∧ deriv potential 1 = 0 ∧
    ∀ t : ℝ, 0 ≤ potential t ∧
      HasDerivAt potential (120 * (t ^ 2 * (t - 1) / (1 + t ^ 2))) t ∧
      HasDerivAt (deriv potential)
        (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t ∧
      |deriv (deriv potential) t| ≤ 360 := by
  sorry

end OMA.S_arxiv_2610_04944
