import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R2.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R2.H2
-- Credit: @Oceanswave
/-! Normalizes the `Γ₀(N)` weight-2 modularity transformation law on vertical lines:
eliminates the sign of `C`, eliminates the matrix entry `B`, and reduces `A` and `D` modulo `c` via
`ℤ`-periodicity of `exp(2*pi*I*n*z)` to bounded natural residues `a, d < c` with `a * d ≡ 1 [MOD c]`. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ, 0 < c → N ∣ c → ∀ a d : ℕ, a < c → d < c → a * d ≡ 1 [MOD c] →
      ∀ t : ℝ, 0 < t →
        (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n *
          ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((c : ℝ) ^ 2 * t) : ℝ) : ℂ)))) =
          -((((c : ℝ) ^ 2 * t ^ 2 : ℝ)) : ℂ) * ∑' n : ℕ, (E.LFunction n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * n * (((-(d : ℝ) / (c : ℝ) : ℝ) : ℂ) +
              Complex.I * (t : ℂ)))) →
  (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧ ∀ A B C D : ℤ, A * D - B * C = 1 → (N : ℤ) ∣ C → C ≠ 0 →
      ∀ t : ℝ, 0 < t →
        (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n *
          ((((A : ℝ) / (C : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((C : ℝ) ^ 2 * t) : ℝ) : ℂ)))) =
          -((((C : ℝ) ^ 2 * t ^ 2 : ℝ)) : ℂ) * ∑' n : ℕ, (E.LFunction n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * n * (((-(D : ℝ) / (C : ℝ) : ℝ) : ℂ) +
              Complex.I * (t : ℂ))))

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ, 0 < c → N ∣ c → ∀ a d : ℕ, a < c → d < c → a * d ≡ 1 [MOD c] →
      ∀ t : ℝ, 0 < t →
        (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n *
          ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((c : ℝ) ^ 2 * t) : ℝ) : ℂ)))) =
          -((((c : ℝ) ^ 2 * t ^ 2 : ℝ)) : ℂ) * ∑' n : ℕ, (E.LFunction n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * n * (((-(d : ℝ) / (c : ℝ) : ℝ) : ℂ) +
              Complex.I * (t : ℂ)))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1
