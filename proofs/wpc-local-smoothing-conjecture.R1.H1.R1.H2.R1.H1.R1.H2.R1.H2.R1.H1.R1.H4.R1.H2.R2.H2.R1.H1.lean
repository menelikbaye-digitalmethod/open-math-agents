import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1

open MeasureTheory Real Set
open scoped ENNReal

theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1.H1 := by
  classical
  intro n s c ξ W p out inp
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  let F : C(UnitAddTorus (Fin (n+2)), ℂ) := ∑ j ∈ s, c j • UnitAddTorus.mFourier j
  have hF : W c 0 = ⇑F := by
    funext x
    simp [W, F, ContinuousMap.sum_apply, smul_eq_mul]
  let N := eLpNorm (W c 0) ⊤ volume
  have hfin : N ≠ ⊤ := by
    unfold N
    rw [hF]
    exact (F.memLp volume ℂ).2.ne
  have hp : 2 < p := by
    dsimp [p]
    have hd : 0 < (n : ℝ) + 1 := by positivity
    have h := (one_lt_div hd).2 (show (n : ℝ) + 1 < n + 2 by linarith)
    linarith
  have hp0 : 0 < p := by linarith
  by_cases hz : N = 0
  · left
    have hfzero : ⇑F =ᵐ[volume] 0 := by
      apply (eLpNorm_eq_zero_iff F.continuous.aestronglyMeasurable (p := ⊤) (by simp)).mp
      simpa only [N, hF] using hz
    have hL : ContinuousMap.toLp 2 volume ℂ F = 0 :=
      Lp.eq_zero_iff_ae_eq_zero.mpr ((ContinuousMap.coeFn_toLp volume F).trans hfzero)
    have hsum : ∑ j ∈ s, c j • UnitAddTorus.mFourierLp 2 j = 0 := by
      simpa only [F, map_sum, map_smul, UnitAddTorus.mFourierLp] using hL
    have hc := linearIndependent_iff'.mp UnitAddTorus.orthonormal_mFourier.linearIndependent s c hsum
    have hW : (fun q : ℝ × UnitAddTorus (Fin (n+2)) => W c q.1 q.2) = 0 := by
      funext q
      exact Finset.sum_eq_zero fun j hj => by simp [hc j hj]
    simp only [out, hW, eLpNorm_zero, ENNReal.zero_rpow_of_pos hp0]
  · right
    let a := N.toReal
    have ha : 0 < a := ENNReal.toReal_pos hz hfin
    have hnorm : ‖a‖ₑ = N := (Real.enorm_of_nonneg ha.le).trans (ENNReal.ofReal_toReal hfin)
    let c' := a⁻¹ • c
    have hW (t : ℝ) (x : UnitAddTorus (Fin (n+2))) : W c t x = a • W c' t x := by
      simp only [W, c', Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      field_simp
    have hinit (r : ℝ≥0∞) : eLpNorm (W c 0) r volume = N * eLpNorm (W c' 0) r volume := by
      rw [show W c 0 = a • W c' 0 from funext (hW 0), eLpNorm_const_smul, hnorm]
    have hZ : ENNReal.ofReal (a ^ p) = N ^ p := by
      rw [← ENNReal.ofReal_rpow_of_nonneg ha.le hp0.le, ENNReal.ofReal_toReal hfin]
    refine ⟨c', a ^ p, Real.rpow_pos_of_pos ha _, ?_, ?_, ?_⟩
    · apply (ENNReal.mul_right_inj hz hfin).mp
      rw [mul_one]
      exact (hinit ⊤).symm
    · dsimp only [out]
      rw [show (fun q : ℝ × UnitAddTorus (Fin (n+2)) => W c q.1 q.2) =
        a • (fun q : ℝ × UnitAddTorus (Fin (n+2)) => W c' q.1 q.2) from
          funext (fun q => hW q.1 q.2), eLpNorm_const_smul, hnorm, hZ,
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    · dsimp only [inp]
      rw [hZ, hinit ⊤, hinit 2, ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hp.le),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2)]
      have hsplit : N ^ p = N ^ (p - 2) * N ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_add _ _ hz hfin, sub_add_cancel]
      rw [hsplit]
      ac_rfl
