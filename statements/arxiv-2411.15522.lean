import Mathlib

namespace OMA.S_arxiv_2411_15522

open Set Filter
open scoped Topology ContDiff

def Profile (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ f 1 = 1 ∧ ∃ ε > 0, ∀ r ∈ Icc 0 ε, f r = 0

noncomputable def radialEnergy (b : ℝ) (n : ℤ) (f : ℝ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, ((deriv f r)^2 + (b * r - n / r)^2 * (f r)^2) * r

noncomputable def diskGroundEnergy (b : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ (n : ℤ) (f : ℝ → ℝ), Profile f ∧ radialEnergy b n f = y}

theorem main : Tendsto diskGroundEnergy atTop atTop := by sorry

end OMA.S_arxiv_2411_15522
