import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1

/-!
# Continuity and dense exponential-rational grid reduction for theta reflection

We separate the analytic regularity of the theta profile on the positive real axis
from the arithmetic reflection identity on the countable dense grid x = exp(q) for
rational q. Passing to logarithmic coordinates and applying density of the rationals
in the reals recovers the full reflection identity for all positive x.
-/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2

/-- The theta profile attached to E over K is continuous on the positive real axis. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ContinuousOn θ (Set.Ioi 0)

/-- The reciprocal reflection identity holds on the dense exponential-rational grid
x = exp(q) for all rational q. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ q : ℚ, θ (c / Real.«exp» (q : ℝ)) =
        (ε / (c : ℂ)) * (Real.«exp» (q : ℝ) : ℂ) ^ 2 * θ (Real.«exp» (q : ℝ))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _
  dsimp only
  let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
    Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
  let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
  have hcont : ContinuousOn θ (Set.Ioi 0) := h1 K E
  obtain ⟨c, hc, ε, hε, hq⟩ := h2 K E
  refine ⟨c, hc, ε, hε, ?_⟩
  let g : ℝ → ℂ := fun t ↦ θ (c / Real.«exp» t)
  let h : ℝ → ℂ := fun t ↦ (ε / (c : ℂ)) * (Real.«exp» t : ℂ) ^ 2 * θ (Real.«exp» t)
  have hg : Continuous g :=
    hcont.comp_continuous
      (continuous_const.«div» Real.continuous_exp fun t ↦ (Real.«exp_pos» t).«ne'»)
      (fun t ↦ div_pos hc (Real.«exp_pos» t))
  have hh : Continuous h :=
    ((continuous_const.«mul» ((Complex.continuous_ofReal.comp Real.continuous_exp).«pow» 2)).«mul»
      (hcont.comp_continuous Real.continuous_exp fun t ↦ Real.«exp_pos» t))
  have hgh : g = h := Rat.denseRange_cast.equalizer hg hh (funext hq)
  intro x hx
  have hlog := congr_fun hgh (Real.«log» x)
  simpa only [g, h, Real.«exp_log» hx] using hlog

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2
