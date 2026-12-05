import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-! Reduce Fourier reflection of the logarithmic theta profile to direct
time-domain reflection g c (-t) = ε * g c t via Fourier time-reversal, and split
the base number field into degree 1 (rational case, accessible via modularity)
and degree at least 2 (higher-degree number fields). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2

open MeasureTheory
open scoped FourierTransform BigOperators

private lemma fourier_reflect_of_time_reflect {f : ℝ → ℂ} {ε : ℂ}
    (h : ∀ t : ℝ, f (-t) = ε * f t) : ∀ y : ℝ, 𝓕 f (-y) = ε * 𝓕 f y := by
  have hfun : (fun t : ℝ ↦ f (-t)) = ε • f := by
    funext t
    simpa only [Pi.smul_apply, smul_eq_mul] using h t
  have he : 𝓕 (ε • f) = ε • 𝓕 f :=
    VectorFourier.fourierIntegral_const_smul _ _ _ _ _
  intro y
  calc
    𝓕 f (-y) = 𝓕⁻ f y := (Real.fourierInv_eq_fourier_neg f y).symm
    _ = 𝓕 (fun t : ℝ ↦ f (-t)) y := congrFun (Real.fourierInv_eq_fourier_comp_neg f) y
    _ = 𝓕 (ε • f) y := by rw [hfun]
    _ = (ε • 𝓕 f) y := congrFun he y
    _ = ε * 𝓕 f y := by simp only [Pi.smul_apply, smul_eq_mul]

/-- Time-domain theta reflection over number fields of degree 1. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.«exp» t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.«exp» t) : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ t : ℝ, g c (-t) = ε * g c t

/-- Time-domain theta reflection over number fields of degree at least 2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.«exp» t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.«exp» t) : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ t : ℝ, g c (-t) = ε * g c t

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1.H2 := by
  intro hdeg1 hdeg2 K _ _ _ E _ d W g
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd : Module.finrank ℚ K = 1
  · obtain ⟨c, hc, ε, hε, hrefl⟩ := hdeg1 K E hd
    exact ⟨c, hc, ε, hε, fourier_reflect_of_time_reflect hrefl⟩
  · have hd2 : 2 ≤ Module.finrank ℚ K := by omega
    obtain ⟨c, hc, ε, hε, hrefl⟩ := hdeg2 K E hd2
    exact ⟨c, hc, ε, hε, fourier_reflect_of_time_reflect hrefl⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2
