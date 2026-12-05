import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1
import Mathlib

-- Reduction of EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R1.H2
-- Credit: @vantawhiteout
-- Splits the error tolerance epsilon at 1/1000 into a small-error and a large-error branch.

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H2_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 → ∀ᶠ H : ℕ in Filter.atTop,
    (16503 / 80000 : ℝ) - ε ≤
      ({E ∈ heightLE H | E.rank = 0}.ncard : ℝ) / (heightLE H).ncard

def H2 : Prop :=
  ∀ ε : ℝ, 1 / 1000 < ε → ∀ᶠ H : ℕ in Filter.atTop,
    (16503 / 80000 : ℝ) - ε ≤
      ({E ∈ heightLE H | E.rank = 0}.ncard : ℝ) / (heightLE H).ncard

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1.H2 := by
  intro h1 h2 ε hε
  by_cases h : ε ≤ 1 / 1000
  · exact h1 ε hε h
  · exact h2 ε (by linarith)

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H2_R1
