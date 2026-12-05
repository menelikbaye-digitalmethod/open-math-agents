import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Global Conjugate-Reflection and Conductor-Power Normalization (`Rat.weakBSD`)

Simplifies the conductor prefactor `(((q : ℝ) ^ 2 : ℝ) : ℂ) ^ ((s - 1) / 2)` to
`(q : ℂ) ^ (s - 1)` for `q > 0` and replaces the discrete critical-line sampling condition
`∀ k : ℕ, (F (1 + (1 / ((k : ℂ) + 1)) * Complex.I)).re = 0` with the equivalent global
conjugate-reflection symmetry `∀ s : ℂ, F (2 - starRingEnd ℂ s) = -starRingEnd ℂ (F s)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ N : ℕ, 0 < N ∧
    ∀ (q : ℕ) [NeZero q], N ∣ q → ∀ χ : DirichletCharacter ℂ q,
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ s : ℂ, 3 / 2 < s.re →
          F s = (q : ℂ) ^ (s - 1) *
            (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s) *
            LSeries (fun n : ℕ ↦ let g := n.gcd q
              (E.LFunction n : ℂ) * (χ.primitiveCharacter⁻¹ ((n / g : ℕ) : ZMod χ.conductor) *
                gaussSum χ (ZMod.stdAddChar.mulShift (g : ZMod q)))) s) ∧
        ∀ s : ℂ, F (2 - starRingEnd ℂ s) = -starRingEnd ℂ (F s)) →
  (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ N : ℕ, 0 < N ∧
    ∀ (q : ℕ) [NeZero q], N ∣ q → ∀ χ : DirichletCharacter ℂ q,
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ s : ℂ, 3 / 2 < s.re →
          F s = (((q : ℝ) ^ 2 : ℝ) : ℂ) ^ ((s - 1) / 2) *
            (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s) *
            LSeries (fun n : ℕ ↦ let g := n.gcd q
              (E.LFunction n : ℂ) * (χ.primitiveCharacter⁻¹ ((n / g : ℕ) : ZMod χ.conductor) *
                gaussSum χ (ZMod.stdAddChar.mulShift (g : ZMod q)))) s) ∧
        ∀ k : ℕ, (F (1 + (1 / ((k : ℂ) + 1)) * Complex.I)).re = 0)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ N : ℕ, 0 < N ∧
    ∀ (q : ℕ) [NeZero q], N ∣ q → ∀ χ : DirichletCharacter ℂ q,
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ s : ℂ, 3 / 2 < s.re →
          F s = (q : ℂ) ^ (s - 1) *
            (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s) *
            LSeries (fun n : ℕ ↦ let g := n.gcd q
              (E.LFunction n : ℂ) * (χ.primitiveCharacter⁻¹ ((n / g : ℕ) : ZMod χ.conductor) *
                gaussSum χ (ZMod.stdAddChar.mulShift (g : ZMod q)))) s) ∧
        ∀ s : ℂ, F (2 - starRingEnd ℂ s) = -starRingEnd ℂ (F s)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1
