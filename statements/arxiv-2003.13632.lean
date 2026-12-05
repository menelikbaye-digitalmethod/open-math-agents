import Mathlib

/-!
# Small-capacity asymptotics for radial slit particles

Frankie Higgs, *SLE scaling limits for a Laplacian random growth model*,
Section 1.1, the asymptotics following Definition 2.
https://arxiv.org/abs/2003.13632

For a radial slit of logarithmic capacity c, the positive base angle and
the slit length are both asymptotic to twice the square root of c as
c decreases to zero. The formulas below solve the two equations for
the angle in (0, π) and the positive length given in the paper.
-/

namespace OMA.S_arxiv_2003_13632

open Filter
open scoped Topology

noncomputable def baseAngle (c : ℝ) : ℝ :=
  2 * Real.arctan (Real.sqrt (Real.exp c - 1))

noncomputable def slitLength (c : ℝ) : ℝ :=
  2 * Real.sqrt (Real.exp c - 1) * (Real.sqrt (Real.exp c - 1) + Real.sqrt (Real.exp c))

theorem main :
    Tendsto (fun c : ℝ => baseAngle c / (2 * Real.sqrt c)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun c : ℝ => slitLength c / (2 * Real.sqrt c)) (𝓝[>] 0) (𝓝 1) := by
  sorry

end OMA.S_arxiv_2003_13632
