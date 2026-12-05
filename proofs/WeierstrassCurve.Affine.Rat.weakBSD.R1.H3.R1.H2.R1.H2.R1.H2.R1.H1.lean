import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Oceanswave (original proof).
/-! Normalize the completed twist using complex-power composition, then take real
parts of the reflection identity at critical-line points. -/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h E _
  obtain ⟨N,hN,h⟩ := h E
  refine ⟨N,hN,?_⟩
  intro q _ hq χ
  obtain ⟨F,hF,hFE,hreflect⟩ := h q hq χ
  refine ⟨F,hF,?_,?_⟩
  · intro s hs
    rw [hFE s hs]
    congr 2
    have hp := Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg q) (2 : ℝ) ((s-1)/2)
    simpa only [Real.rpow_two, Complex.ofReal_ofNat, Complex.ofReal_natCast,
      show (2 : ℂ) * ((s - 1) / 2) = s - 1 by ring] using hp
  · intro k
    have hz : (2 : ℂ) - starRingEnd ℂ (1 + (1 / ((k : ℂ) + 1)) * Complex.I) =
        1 + (1 / ((k : ℂ) + 1)) * Complex.I := by
      simp
      ring
    have hr := congrArg Complex.re (hreflect (1 + (1 / ((k : ℂ) + 1)) * Complex.I))
    rw [hz] at hr
    simp only [Complex.neg_re, Complex.conj_re] at hr
    linarith
