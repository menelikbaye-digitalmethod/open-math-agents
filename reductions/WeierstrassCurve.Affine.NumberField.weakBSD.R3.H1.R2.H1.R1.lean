import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2
import Mathlib.Analysis.Meromorphic.NormalForm

/-! Meromorphic continuation and exclusion of poles are separate analytic inputs. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1

lemma gamma_nonzero {z : ℂ} (hz : 0 < z.re) : Complex.Gammaℂ z ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  exact mul_ne_zero (by simp [Real.pi_ne_zero]) (Complex.Gamma_ne_zero_of_re_pos hz)

lemma gamma_analytic {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Complex.Gammaℂ z := by
  have h := (Complex.differentiable_Gammaℂ_inv.analyticAt z).inv (inv_ne_zero (gamma_nonzero hz))
  change AnalyticAt ℂ (fun s ↦ ((Complex.Gammaℂ s)⁻¹)⁻¹) z at h
  simpa only [inv_inv] using h

/-- Continue the finite Euler series meromorphically to the required half-plane.
On the original domain of absolute convergence it remains analytic. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ G : ℂ → ℂ, MeromorphicOn G {z | 1/2 < z.re} ∧
      AnalyticOnNhd ℂ G {z | 3/2 < z.re} ∧
      ∀ z : ℂ, 3/2 < z.re → G z = E.LSeries z

/-- The meromorphic germ of the finite Euler series has no poles in the
part of the larger half-plane not supplied by absolute convergence. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (G : ℂ → ℂ),
    MeromorphicOn G {z | 1/2 < z.re} →
    (∀ z : ℂ, 3/2 < z.re → G z = E.LSeries z) →
    ∀ z : ℂ, 1/2 < z.re → z.re ≤ 3/2 → 0 ≤ meromorphicOrderAt G z

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2.H1 := by
  intro hm hp K _ _ _ E _
  obtain ⟨G, hG, hGa, hmatch⟩ := hm K E
  let U : Set ℂ := {z | 1/2 < z.re}
  let N := toMeromorphicNFOn G U
  have hN : MeromorphicNFOn N U := meromorphicNFOn_toMeromorphicNFOn G U
  have hNa : AnalyticOnNhd ℂ N U := by
    intro z hz
    apply (hN hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [show meromorphicOrderAt N z = meromorphicOrderAt G z from
      meromorphicOrderAt_toMeromorphicNFOn hG hz]
    by_cases hr : 3/2 < z.re
    · exact (hGa z hr).meromorphicOrderAt_nonneg
    · exact hp K E G hG hmatch z hz (le_of_not_gt hr)
  refine ⟨fun z ↦ N z * (Complex.Gammaℂ z) ^ Module.finrank ℚ K, ?_, ?_⟩
  · intro z hz
    have hz' : 1/2 < z.re := hz
    exact (hNa z hz).mul ((gamma_analytic (by linarith : 0 < z.re)).pow _)
  · intro z hz
    have hzU : z ∈ U := by change 1/2 < z.re; linarith
    have heq : N z = G z := by
      exact (toMeromorphicNFOn_eq_toMeromorphicNFAt hG hzU).trans
        (congrFun (toMeromorphicNFAt_eq_self.mpr (hGa z hz).meromorphicNFAt) z)
    change (N z * Complex.Gammaℂ z ^ _) * (Complex.Gammaℂ z)⁻¹ ^ _ = _
    rw [heq, mul_assoc, ← mul_pow, mul_inv_cancel₀ (gamma_nonzero (by linarith : 0 < z.re)),
      one_pow, mul_one, hmatch z hz]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1
