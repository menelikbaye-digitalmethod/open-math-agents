import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2
import Mathlib

/-!
Separate the finite diagonal Taylor gap at s = 1 for rank >= 2 into:
- H1 (Analytic continuation and diagonal Taylor convergence): E admits an entire
  continuation F whose central derivatives `iteratedDeriv j F 1` are the limits of
  the truncated Taylor sums `T j K` expanded around s = 4.
- H2 (Analytic rank upper bound): whenever F(1) = 0 and F'(1) = 0, some derivative
  `iteratedDeriv j F 1` with `j <= Module.finrank ℤ E.Point` is nonzero.
By uniqueness of limits in ℂ and continuity of the norm, H1 and H2 immediately yield
an eventual (hence frequent) positive lower bound `‖c‖ / 2 <= ‖T j K‖`.
-/

open Filter
open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3

/-- Every elliptic curve over `ℚ` admits an entire continuation `F` whose `j`-th
derivative at `s = 1` is the limit of the diagonal truncated Taylor sums `T j K`
expanded at `s = 4`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    ∃ F : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E F ∧
      ∀ j : ℕ, Tendsto (T j) atTop (𝓝 (iteratedDeriv j F 1))

/-- Upper bound on the analytic order of vanishing at `s = 1` when `F(1) = F'(1) = 0`:
some central derivative `iteratedDeriv j F 1` with `j ≤ Module.finrank ℤ E.Point` is
nonzero. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E F → F 1 = 0 → deriv F 1 = 0 →
    ∃ j ≤ Module.finrank ℤ E.Point, iteratedDeriv j F 1 ≠ 0

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.H3 := by
  intro h1 h2 E hE
  dsimp only [OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.H3]
  intro hT0
  obtain ⟨F, hF, hconv⟩ := h1 E
  have hF0 : F 1 = 0 := by
    have h0 := hconv 0
    rw [iteratedDeriv_zero] at h0
    exact tendsto_nhds_unique h0 (hT0 0 (by omega))
  have hF1 : deriv F 1 = 0 := by
    have h1' := hconv 1
    rw [iteratedDeriv_one] at h1'
    exact tendsto_nhds_unique h1' (hT0 1 (by omega))
  obtain ⟨j, hj_le, hj_ne⟩ := h2 E F hF hF0 hF1
  have hnorm_pos : 0 < ‖iteratedDeriv j F 1‖ := norm_pos_iff.mpr hj_ne
  refine ⟨‖iteratedDeriv j F 1‖ / 2, half_pos hnorm_pos, ?_⟩
  have hnorm_tendsto : Tendsto (fun K ↦ ‖∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
      ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
        LSeries.term (LSeries.logMul^[k + j] (fun n : ℕ ↦ (E.LFunction n : ℂ))) 4 n)) *
      (1 - 4 : ℂ) ^ k‖) atTop (𝓝 ‖iteratedDeriv j F 1‖) :=
    (hconv j).norm
  have hev : ∀ᶠ K in atTop, ‖iteratedDeriv j F 1‖ / 2 ≤
      ‖∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] (fun n : ℕ ↦ (E.LFunction n : ℂ))) 4 n)) *
        (1 - 4 : ℂ) ^ k‖ := by
    have hlt : ‖iteratedDeriv j F 1‖ / 2 < ‖iteratedDeriv j F 1‖ := half_lt_self hnorm_pos
    exact (hnorm_tendsto.eventually (Ioi_mem_nhds hlt)).mono fun K hK ↦ le_of_lt hK
  exact (hev.mono fun K hK ↦ ⟨j, hj_le, hK⟩).frequently

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3
