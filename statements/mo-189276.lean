import Mathlib

namespace OMA.S_mo_189276

/-- For every `p > 2` and `s ≥ 1`, there is no locally bounded estimate controlling
`‖u''‖_{L^p(0,1)}` in terms of `‖Δ_p u‖_{L^2(0,1)}` and `‖u‖_{L^s(0,1)}` on
`C^∞([0, 1]) ∩ W^{1,p}_0(0, 1)`. -/
theorem main :
    ∀ p s : ℝ, 2 < p → 1 ≤ s →
      ∀ M ε : ℝ, 0 < M → 0 < ε →
        ∃ u : ℝ → ℝ,
          ContDiff ℝ ⊤ u ∧
          u 0 = 0 ∧
          u 1 = 0 ∧
          (∫ x in (0 : ℝ)..1,
            |deriv (fun t => |deriv u t| ^ (p - 2) * deriv u t) x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) < ε ∧
          (∫ x in (0 : ℝ)..1, |u x| ^ s) ^ (1 / s) < ε ∧
          M < (∫ x in (0 : ℝ)..1, |deriv (deriv u) x| ^ p) ^ (1 / p) := by
  sorry

end OMA.S_mo_189276
