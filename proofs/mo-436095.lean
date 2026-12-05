import OMAStatements.S_mo_436095
-- Credit: @RGerhardt-Pressmind
open OMA.S_mo_436095
open Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_436095.main := by
  refine ⟨?_,?_,?_⟩
  · intro t h _;unfold arc chord; linarith [Real.sin_lt h]
  · intro γ T hγ hT
    let t := min 1 (min γ T)/2
    have hp : 0<t := by dsimp [t]; positivity
    have t1 : t ≤ 1 := by dsimp [t];linarith [min_le_left (1:ℝ) (min γ T)]
    have tg : t≤γ := by dsimp [t];linarith [min_le_right (1:ℝ) (min γ T),min_le_left γ T]
    have tT : t<T := by dsimp [t];linarith [min_le_right (1:ℝ) (min γ T),min_le_right γ T]
    refine ⟨t,hp,tT,by linarith [Real.pi_gt_three],?_⟩
    have sq := mul_le_mul_of_nonneg_left t1 hp.le
    have cu := mul_le_mul_of_nonneg_left (le_trans (by simpa using sq) tg) hp.le
    unfold arc chord
    nlinarith only [Real.sin_gt_sub_cube hp,cu,mul_pos hp hγ]
  · intro area s m deriv hs hm
    by_contra! contra
    have minimum : IsLocalMin area 0 :=
      Filter.Eventually.of_forall (fun t => le_trans contra (hm t))
    have z := minimum.hasDerivAt_eq_zero deriv
    linarith
