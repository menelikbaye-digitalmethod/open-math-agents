import Mathlib

/-!
Emanuele Munarini's A188266 is the coefficient of degree n of the reciprocal
of F(−1/2,1/2;1;16x). The following ratio defines the classical Gaussian
hypergeometric coefficients with these parameters. The asymptotic conjecture
is due to Václav Kotesovec.
-/

namespace OMA.S_oeis_a188266

open PowerSeries Filter
open scoped Topology

noncomputable def hg : ℕ → ℝ
  | 0 => 1
  | n+1 => hg n * (n-1/2 : ℝ) * (n+1/2 : ℝ) / (n+1)^2

noncomputable def hypergeometric : PowerSeries ℝ := PowerSeries.mk hg

noncomputable def value (n : ℕ) : ℝ :=
  PowerSeries.coeff n ((PowerSeries.rescale 16 hypergeometric)⁻¹)

theorem main : Tendsto (fun n : ℕ => (n:ℝ)^2 * value n / 16^n) atTop (𝓝 (Real.pi/8)) := by
  sorry

end OMA.S_oeis_a188266
