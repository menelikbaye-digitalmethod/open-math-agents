import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2
-- Credit: @Ankur-Deka

/-!
Meromorphic continuation of the L-series splits by the degree of the number field `K` over
`ℚ`: the case `K = ℚ` (modularity, i.e. automorphy of the L-series, is the Wiles /
Taylor-Wiles / Breuil-Conrad-Diamond-Taylor theorem) and the case of a proper extension
(automorphy over general number fields is a much deeper, largely open area). Neither case
alone covers every `K`, so both pieces are needed.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases h : Module.finrank ℚ K = 1
  · exact h1 K E h
  · exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1
