import OMAReductions.R_Bloch_blochConstant_exact_value_R1

-- Reduction Bloch.blochConstant_exact_value.R1.H2.R1 of step Bloch.blochConstant_exact_value.R1.H2
-- Credit: @Oceanswave

/-!
# Translation-Normalized Open-Supremum Reduction of the Ahlfors–Grunsky Bloch Lower Bound (`Bloch`)

Unfolds `Bloch.blochConstant` (`sSup` over admissible schlicht radii) and eliminates both `sSup`
and the unnormalized base value `f 0`: translating `f` to `g z := f z - f 0` preserves
holomorphicity on `Metric.ball 0 1`, `deriv g 0 = 1`, injectivity, and schlicht-disk radii,
reducing the Ahlfors–Grunsky lower bound equivalently to showing that every normalized holomorphic
map (`f 0 = 0`, `deriv f 0 = 1`) covers a schlicht disk of every positive radius `B` strictly below
the Ahlfors–Grunsky constant.
-/

namespace OMA.R_Bloch_blochConstant_exact_value_R1_H2_R1

def H1 : Prop :=
  (∀ B : ℝ, 0 < B →
    B < Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3)) →
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) → f 0 = 0 → deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ Metric.ball 0 1 ∧ ∃ x, f '' S = Metric.ball x B ∧ Set.InjOn f S) →
  (Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3)) ≤
    Bloch.blochConstant)

def H2 : Prop :=
  ∀ B : ℝ, 0 < B →
    B < Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3)) →
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) → f 0 = 0 → deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ Metric.ball 0 1 ∧ ∃ x, f '' S = Metric.ball x B ∧ Set.InjOn f S

theorem main : H1 → H2 → OMA.R_Bloch_blochConstant_exact_value_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Bloch_blochConstant_exact_value_R1_H2_R1
