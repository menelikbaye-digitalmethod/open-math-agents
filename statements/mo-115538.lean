import Mathlib

/-! Source: https://mathoverflow.net/questions/115538 -/

namespace OMA.S_mo_115538

open MeasureTheory ProbabilityTheory

/-- An integrable envelope allows differentiation under a regular conditional law for every parameter almost surely, including substitution of a conditioning-measurable parameter. -/
theorem main : ∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω),
  letI : MeasurableSpace Ω := mΩ;
  m ≤ mΩ →
  ∀ (H D : ℝ × Ω → E) (M : Ω → ℝ), Measurable H → Measurable D → Integrable M P →
    (∀ t ω, HasDerivAt (fun s => H (s, ω)) (D (t, ω)) t) →
    (∀ t ω, ‖H (t, ω)‖ ≤ M ω ∧ ‖D (t, ω)‖ ≤ M ω) →
    let F := fun ω t => ∫ y, H (t, y) ∂condExpKernel (mΩ := mΩ) P m ω;
    let G := fun ω t => ∫ y, D (t, y) ∂condExpKernel (mΩ := mΩ) P m ω;
    (∀ t, (fun ω => F ω t) =ᵐ[P] P[fun ω => H (t, ω) | m]) ∧
    (∀ t, (fun ω => G ω t) =ᵐ[P] P[fun ω => D (t, ω) | m]) ∧
    (∀ᵐ ω ∂P, ∀ t, HasDerivAt (F ω) (G ω t) t) ∧
    ∀ u : Ω → ℝ, Measurable[m, borel ℝ] u →
      (fun ω => G ω (u ω)) =ᵐ[P] P[fun ω => D (u ω, ω) | m] := by sorry

end OMA.S_mo_115538
