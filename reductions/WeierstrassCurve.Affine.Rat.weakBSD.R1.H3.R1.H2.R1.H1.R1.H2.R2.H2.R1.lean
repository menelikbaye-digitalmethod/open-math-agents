import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2
-- Credit: @Oceanswave
/-! Eliminates `ℚ`, `Asymptotics.IsBigO`, the right-punctured neighborhood filter, and `Real.rpow`
from rapid cusp decay, reducing it to coprime natural cusps `(a, c)` with `0 < c`, `a < c` and
explicit norm bounds `≤ C * y ^ N` on `(0, 1)`. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1

open Complex Filter Asymptotics Topology

def H1 : Prop :=
  (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a c : ℕ), 0 < c → a < c → Nat.Coprime a c →
    ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → y < 1 →
      ‖∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n *
          ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * y))‖ ≤ C * y ^ N) →
  (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ r : ℚ, 0 ≤ r → r < 1 → ∀ N : ℕ,
    (fun y : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * n * (((r : ℝ) : ℂ) + Complex.I * y)))
      =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ))

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a c : ℕ), 0 < c → a < c → Nat.Coprime a c →
    ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → y < 1 →
      ‖∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n *
          ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * y))‖ ≤ C * y ^ N

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1
