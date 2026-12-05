import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! Separate the Hasse coefficient bound from the Dirichlet-series comparison. -/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1

/-- Hasse's bound and the local Euler recurrences give a divisor-weighted
square-root bound for the global Dirichlet coefficients. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (n : ℕ), 0 < n →
    ‖(E.LFunction n : ℂ)‖ ≤
      (n.divisorsAntidiagonal.card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)

/-- Absolute convergence from the divisor-weighted square-root bound. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℂ) (s : ℂ), 3 / 2 < s.re →
    (∀ n : ℕ, 0 < n → ‖a n‖ ≤
      (n.divisorsAntidiagonal.card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) →
    LSeriesSummable a s

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3.H1 := by
  intro hcoeff hconv E _ s hs
  exact hconv _ s hs (hcoeff E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1
