import OMAReductions.R_opg_continous_analogue_of_hirsch_conjecture_R1

-- Step opg-continous-analogue-of-hirsch-conjecture.R1.H2: hypothesis H2 of reduction
-- opg-continous-analogue-of-hirsch-conjecture.R1

/-! Two vectors that are (1/5)-dominated by distinct coordinate axes have normalized inner
product at most 2/5, hence angle at least pi/3. Consecutive chords have indices of different
parity, so each of the m turning angles is at least pi/3. -/

namespace OMA.H2aux

lemma angle_ge {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) (j j' : Fin n) (hj : j ≠ j')
    (hv0 : 0 < v.ofLp j)
    (hv : ‖v - (v.ofLp j) • EuclideanSpace.single j (1 : ℝ)‖ ≤ (1 / 5 : ℝ) * v.ofLp j)
    (hw0 : 0 < w.ofLp j')
    (hw : ‖w - (w.ofLp j') • EuclideanSpace.single j' (1 : ℝ)‖ ≤ (1 / 5 : ℝ) * w.ofLp j') :
    Real.pi / 3 ≤ InnerProductGeometry.angle v w := by
  have ha : v.ofLp j ≤ ‖v‖ :=
    le_trans (le_abs_self _) (by simpa using PiLp.norm_apply_le v j)
  have hb : w.ofLp j' ≤ ‖w‖ :=
    le_trans (le_abs_self _) (by simpa using PiLp.norm_apply_le w j')
  have hpj : |v.ofLp j'| ≤ (1 / 5 : ℝ) * v.ofLp j := by
    have h1 := PiLp.norm_apply_le (v - (v.ofLp j) • EuclideanSpace.single j (1 : ℝ)) j'
    have h2 : (v - (v.ofLp j) • EuclideanSpace.single j (1 : ℝ)).ofLp j' = v.ofLp j' := by
      simp [hj, hj.symm]
    rw [h2, Real.norm_eq_abs] at h1
    linarith
  have hs : inner ℝ v (EuclideanSpace.single j' (1 : ℝ)) = v.ofLp j' := by
    simp [EuclideanSpace.inner_single_right]
  have hin : inner ℝ v w = w.ofLp j' * v.ofLp j' +
      inner ℝ v (w - (w.ofLp j') • EuclideanSpace.single j' (1 : ℝ)) := by
    rw [inner_sub_right, inner_smul_right, hs]
    ring
  have hq := real_inner_le_norm v (w - (w.ofLp j') • EuclideanSpace.single j' (1 : ℝ))
  have hvpos : 0 < ‖v‖ := lt_of_lt_of_le hv0 ha
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le hw0 hb
  have t1 : w.ofLp j' * v.ofLp j' ≤ ‖w‖ * ((1 / 5 : ℝ) * ‖v‖) := by
    have : v.ofLp j' ≤ (1 / 5 : ℝ) * ‖v‖ := by linarith [le_abs_self (v.ofLp j')]
    calc w.ofLp j' * v.ofLp j' ≤ w.ofLp j' * ((1 / 5 : ℝ) * ‖v‖) :=
          mul_le_mul_of_nonneg_left this hw0.le
      _ ≤ ‖w‖ * ((1 / 5 : ℝ) * ‖v‖) := mul_le_mul_of_nonneg_right hb (by positivity)
  have t2 : ‖v‖ * ‖w - (w.ofLp j') • EuclideanSpace.single j' (1 : ℝ)‖ ≤
      ‖v‖ * ((1 / 5 : ℝ) * ‖w‖) :=
    mul_le_mul_of_nonneg_left (by linarith) hvpos.le
  have hmain : inner ℝ v w ≤ (1 / 2 : ℝ) * (‖v‖ * ‖w‖) := by
    have hp : 0 < ‖v‖ * ‖w‖ := mul_pos hvpos hwpos
    nlinarith
  have hcos : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  unfold InnerProductGeometry.angle
  rw [← hcos]
  apply Real.arccos_le_arccos
  rw [div_le_iff₀ (mul_pos hvpos hwpos)]
  exact hmain

end OMA.H2aux

theorem OMA.solution : OMA.R_opg_continous_analogue_of_hirsch_conjecture_R1.H2 := by
  intro n m z i₀ i₁ hne h
  refine ⟨fun k heq => ?_, ?_⟩
  · have h1 := (h k).1
    simp [heq] at h1
  · unfold OMA.S_opg_continous_analogue_of_hirsch_conjecture.turningSum
    have hc : (m : ℝ) * (Real.pi / 3) = ∑ _i : Fin m, Real.pi / 3 := by simp
    rw [hc]
    apply Finset.sum_le_sum
    intro i _
    have h1 := h i.castSucc
    have h2 := h i.succ
    simp only [Fin.coe_castSucc, Fin.val_succ, Fin.succ_castSucc] at h1 h2
    by_cases hp : i.val % 2 = 0
    · have hp' : ¬ ((i.val + 1) % 2 = 0) := by omega
      rw [if_pos hp] at h1
      rw [if_neg hp'] at h2
      exact OMA.H2aux.angle_ge _ _ i₀ i₁ hne h1.1 h1.2 h2.1 h2.2
    · have hp' : (i.val + 1) % 2 = 0 := by omega
      rw [if_neg hp] at h1
      rw [if_pos hp'] at h2
      exact OMA.H2aux.angle_ge _ _ i₁ i₀ hne.symm h1.1 h1.2 h2.1 h2.2
