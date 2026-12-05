import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R2.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R2.H2
-- Credit: @Oceanswave

/-!
# Lowest-Terms Periodic and Natural-Exponent Normalization of Cusp Decay (`Rat.weakBSD`)

Unfolds the chosen witness `additiveKernel_ex.choose` via `additiveKernel_ex.choose_spec`,
reduces an arbitrary rational cusp `r : ℚ` modulo `ℤ` into a lowest-terms fraction `a / c ∈ [0, 1)`
using `ℤ`-periodicity of `Complex.exp (2 * π * I * n * r)`, replaces real exponents `p : ℝ`
with natural exponents `N : ℕ`, and replaces `Asymptotics.IsBigO` on `𝓝[>] 0` with an explicit
polynomial bound `≤ C * y ^ N` on `(0, 1)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a c : ℕ), 0 < c → a < c → Nat.Coprime a c →
    ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → y < 1 →
      ‖∑' n : ℕ, (E.LFunction n : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * n * (((a : ℝ) / (c : ℝ) : ℝ) : ℂ)) *
          (Real.exp (-(2 * Real.pi * n * y)) : ℂ))‖ ≤ C * y ^ N) →
  (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (r : ℚ) (p : ℝ),
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.additiveKernel_ex.choose
        (fun n : ℕ ↦ (E.LFunction n : ℂ)) (r : ℝ))
      (fun y : ℝ ↦ y ^ p))

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a c : ℕ), 0 < c → a < c → Nat.Coprime a c →
    ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → y < 1 →
      ‖∑' n : ℕ, (E.LFunction n : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * n * (((a : ℝ) / (c : ℝ) : ℝ) : ℂ)) *
          (Real.exp (-(2 * Real.pi * n * y)) : ℂ))‖ ≤ C * y ^ N

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1
