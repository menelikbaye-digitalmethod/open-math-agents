import OMAReductions.R_ERH_extended_riemann_hypothesis_R2
import Mathlib

-- Reduction 2 of ERH.extended_riemann_hypothesis.R2.H2
-- Credit: @vantawhiteout
-- Splits the real part of s at 1/2.

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2

def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re ≤ 1 / 2 → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2.H2 := by
  intro h1 h2 q inst χ hχ s hre0 hre1 hzero
  by_cases h : s.re ≤ 1 / 2
  · exact h1 q χ hχ s hre0 h hre1 hzero
  · exact h2 q χ hχ s (by linarith) hre1 hzero

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2
