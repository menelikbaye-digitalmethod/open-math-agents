import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1
import Mathlib

-- Reduction of ERH.extended_riemann_hypothesis.R3.H2.R1.H3
-- Credit: @vantawhiteout
-- Splits the real part of s at 3/4.

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ), ERH.IsDedekindZeta K Z →
    ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 3 / 4 → Z s ≠ 0

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ), ERH.IsDedekindZeta K Z →
    ∀ s : ℂ, 3 / 4 < s.re → s.re ≤ 31 / 32 → Z s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1.H3 := by
  intro h1 h2 K instF instNF Z hZ s hre hle
  by_cases h : s.re ≤ 3 / 4
  · exact h1 K Z hZ s hre h
  · exact h2 K Z hZ s (by linarith) hle

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1
