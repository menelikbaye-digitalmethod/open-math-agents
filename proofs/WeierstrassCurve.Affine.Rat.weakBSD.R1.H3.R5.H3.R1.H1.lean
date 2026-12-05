import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H3_R1

-- Credit: @Oceanswave

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H3.R1.H1`

Constructs the ratio function `w z = ε * γ (2 - z) / γ z` from the completed Gamma factor
`γ z = N^(z/2) * (2π)^(-z) * Γ(z)`. Continuity and nonvanishing of `γ` at `z = 1` follow from
`Complex.differentiableAt_Gamma_one`, `Complex.Gamma_one`, and `Complex.cpow_def_of_ne_zero`,
yielding `ContinuousAt w 1`, `w 1 = ε`, and `L z = w z * L (2 - z)` near `z = 1`.
-/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H3_R1.H1 := by
  intro N ε L hN hfe
  let γ : ℂ → ℂ := fun z => (N : ℂ) ^ (z / 2) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z
  let w : ℂ → ℂ := fun z => ε * (γ (2 - z) / γ z)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h2pi0 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow1_cont : Continuous (fun z : ℂ => (N : ℂ) ^ (z / 2)) := by
    have heq : (fun z : ℂ => (N : ℂ) ^ (z / 2)) =
        fun z : ℂ => Complex.exp (Complex.log (N : ℂ) * (z / 2)) := by
      funext z
      exact Complex.cpow_def_of_ne_zero hN0 (z / 2)
    rw [heq]
    exact Complex.continuous_exp.comp (continuous_const.mul (continuous_id.div_const 2))
  have hpow2_cont : Continuous (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) := by
    have heq : (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) =
        fun z : ℂ => Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * (-z)) := by
      funext z
      exact Complex.cpow_def_of_ne_zero h2pi0 (-z)
    rw [heq]
    exact Complex.continuous_exp.comp (continuous_const.mul continuous_neg)
  have hγ_cont : ContinuousAt γ 1 :=
    (hpow1_cont.continuousAt.mul hpow2_cont.continuousAt).mul
      Complex.differentiableAt_Gamma_one.continuousAt
  have hγ_ne : γ 1 ≠ 0 := by
    dsimp only [γ]
    rw [Complex.cpow_def_of_ne_zero hN0, Complex.cpow_def_of_ne_zero h2pi0, Complex.Gamma_one]
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) one_ne_zero
  have hsub_cont : ContinuousAt (fun z : ℂ => (2 : ℂ) - z) 1 :=
    continuousAt_const.sub continuousAt_id
  have hγ_ref_cont : ContinuousAt (fun z : ℂ => γ (2 - z)) 1 := by
    have h1 : (2 : ℂ) - 1 = 1 := by norm_num
    have hc : ContinuousAt γ ((2 : ℂ) - 1) := by rwa [h1]
    exact hc.comp hsub_cont
  have hw_cont : ContinuousAt w 1 :=
    continuousAt_const.mul (hγ_ref_cont.div hγ_cont hγ_ne)
  have hw1 : w 1 = ε := by
    dsimp only [w]
    rw [show (2 : ℂ) - 1 = 1 by norm_num, div_self hγ_ne, mul_one]
  refine ⟨w, hw_cont, hw1, ?_⟩
  have hγ_ev : ∀ᶠ z : ℂ in nhds (1 : ℂ), γ z ≠ 0 := hγ_cont.tendsto.eventually_ne hγ_ne
  filter_upwards [hfe, hγ_ev] with z hfz hγz
  have hfz' : γ z * L z = ε * (γ (2 - z) * L (2 - z)) := hfz
  dsimp only [w]
  apply mul_left_cancel₀ hγz
  calc γ z * L z = ε * (γ (2 - z) * L (2 - z)) := hfz'
    _ = ε * (γ z * (γ (2 - z) / γ z) * L (2 - z)) := by rw [mul_div_cancel₀ _ hγz]
    _ = γ z * (ε * (γ (2 - z) / γ z) * L (2 - z)) := by ring
