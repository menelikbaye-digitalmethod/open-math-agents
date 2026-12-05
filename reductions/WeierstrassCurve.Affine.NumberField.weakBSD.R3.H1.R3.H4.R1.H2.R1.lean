import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4.R1.H2
-- Credit: @CrimsonSithria

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H2_R1

open Filter Topology Asymptotics NumberField

/-- Absolute convergence at the base point used for the positive-time heat sums. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3

/-- The elliptic L-series has an entire continuation with polynomial growth in vertical strips. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ z : ℂ, 3 < z.re → L z = LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) z) ∧
      ∀ σ₀ σ₁ : ℝ, ∃ C : ℝ, ∃ q : ℕ, ∀ z : ℂ,
        σ₀ ≤ z.re → z.re ≤ σ₁ → ‖L z‖ ≤ C * (1 + |z.im|) ^ q

/-- Inverse Mellin inversion turns an entire Dirichlet series of polynomial strip growth
into bounded weighted heat sums at zero. -/
def H3 : Prop := ∀ a : ℕ → ℂ,
    LSeriesSummable a 3 →
    (∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ z : ℂ, 3 < z.re → L z = LSeries a z) ∧
      ∀ σ₀ σ₁ : ℝ, ∃ C : ℝ, ∃ q : ℕ, ∀ z : ℂ,
        σ₀ ≤ z.re → z.re ≤ σ₁ → ‖L z‖ ≤ C * (1 + |z.im|) ^ q) →
    ∀ m : ℕ,
      (fun t : ℝ ↦ ∑' n : ℕ, ((n+1 : ℕ) : ℂ)^m * a (n+1) *
        Real.exp (-((n+1 : ℕ) : ℝ) * t)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1.H2 := by
  intro hconv hcont hmellin K _ _ _ E _ hreal hcm N
  refine ⟨N, le_rfl, ?_⟩
  exact hmellin (fun n : ℕ ↦ (E.LFunction n : ℂ))
    (hconv K E hreal hcm) (hcont K E hreal hcm) N

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H2_R1
