import OMAStatements.S_mo_442265
import Mathlib

-- Problem: Comparison principle for Elliptic PDE with exponential nonlinearity (MathOverflow 442265)
-- Upstream: statements/mo-442265.lean (declaration OMA.S_mo_442265.main)
-- Refutation in dimension 2 with R = 1: the two radial Liouville solutions
-- u_k(x) = log (8 k) - 2 log (1 + k |x|^2) with k = 1/2 and k = 2 agree on |x| = 1.
-- phi = u_(1/2), psi = u_2 (psi satisfies the flux condition with equality),
-- but psi > phi at |x| = 1/2 and the mass of psi on the unit disc is larger.

open MeasureTheory

namespace OMA.Sol442265

noncomputable def u (k t : ℝ) : ℝ := Real.log (8 * k) - 2 * Real.log (1 + k * t ^ 2)

lemma exp_u (k : ℝ) (hk : 0 < k) (t : ℝ) : Real.exp (u k t) = 8 * k / (1 + k * t ^ 2) ^ 2 := by
  unfold u
  have hp : 0 < 1 + k * t ^ 2 := by positivity
  have h2 : 2 * Real.log (1 + k * t ^ 2) = Real.log ((1 + k * t ^ 2) ^ 2) := by
    rw [Real.log_pow]; norm_num
  rw [h2, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]

lemma contDiff_U (k : ℝ) (hk : 0 < k) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun x : (EuclideanSpace ℝ (Fin 2)) => u k ‖x‖) := by
  unfold u
  exact contDiff_const.sub (contDiff_const.mul
    ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).log
      fun x => by positivity))

lemma anti_u (k : ℝ) (hk : 0 < k) (R : ℝ) : AntitoneOn (u k) (Set.Icc 0 R) := by
  intro a ha b hb hab
  unfold u
  have : k * a ^ 2 ≤ k * b ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 hab 2) hk.le
  have := Real.log_le_log (by positivity : (0:ℝ) < 1 + k * a ^ 2) (by linarith : 1 + k * a ^ 2 ≤ 1 + k * b ^ 2)
  linarith

lemma fderiv_U_apply (k : ℝ) (hk : 0 < k) (y v : (EuclideanSpace ℝ (Fin 2))) :
    fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin 2)) => u k ‖x‖) y v = -4 * k * inner ℝ y v / (1 + k * ‖y‖ ^ 2) := by
  have h1 : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin 2)) => ‖x‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hpos : 0 < 1 + k * ‖y‖ ^ 2 := by positivity
  have h3 := ((((h1.const_mul k).const_add 1).log hpos.ne').const_mul 2).const_sub (Real.log (8 * k))
  have : (fun x : (EuclideanSpace ℝ (Fin 2)) => u k ‖x‖) = fun x => Real.log (8 * k) - 2 * Real.log (1 + k * ‖x‖ ^ 2) := rfl
  rw [this, h3.fderiv]
  simp
  field_simp
  ring


lemma norm_fderiv_U (k : ℝ) (hk : 0 < k) (y : (EuclideanSpace ℝ (Fin 2))) :
    ‖fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin 2)) => u k ‖x‖) y‖ = 4 * k * ‖y‖ / (1 + k * ‖y‖ ^ 2) := by
  have hpos : 0 < 1 + k * ‖y‖ ^ 2 := by positivity
  have he : fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin 2)) => u k ‖x‖) y = (-4 * k / (1 + k * ‖y‖ ^ 2)) • innerSL ℝ y := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_U_apply k hk]
    simp
    ring
  rw [he, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  rw [abs_of_neg (by linarith : -4 * k < 0)]
  ring

lemma fderiv_G_apply (k : ℝ) (hk : 0 < k) (x e : (EuclideanSpace ℝ (Fin 2))) :
    fderiv ℝ (fun y => fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin 2)) => u k ‖x‖) y e) x e =
      -4 * k * (inner ℝ e e * (1 + k * ‖x‖ ^ 2) - 2 * k * inner ℝ x e ^ 2) / (1 + k * ‖x‖ ^ 2) ^ 2 := by
  have hfun : (fun y => fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin 2)) => u k ‖x‖) y e) =
      fun y => (-4 * k * inner ℝ e y) / (1 + k * ‖y‖ ^ 2) := by
    funext y; rw [fderiv_U_apply k hk, real_inner_comm]
  rw [hfun]
  have hI : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 2)) => inner ℝ e y) (innerSL ℝ e) x := by
    simpa using (innerSL ℝ e).hasFDerivAt (x := x)
  have h1 : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin 2)) => ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hpos : 0 < 1 + k * ‖x‖ ^ 2 := by positivity
  have hInv := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x ((h1.const_mul k).const_add 1)
  have hD0 := (hI.const_mul (-4 * k)).fun_mul hInv
  have hD : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 2)) => (-4 * k * inner ℝ e y) * (1 + k * ‖y‖ ^ 2)⁻¹) _ x := hD0
  have hf : (fun y : (EuclideanSpace ℝ (Fin 2)) => (-4 * k * inner ℝ e y) / (1 + k * ‖y‖ ^ 2)) =
      fun y => (-4 * k * inner ℝ e y) * (1 + k * ‖y‖ ^ 2)⁻¹ := by
    funext y; rw [div_eq_mul_inv]
  rw [hf, hD.fderiv]
  simp
  rw [real_inner_comm e x]
  field_simp
  ring

lemma lap_U (k : ℝ) (hk : 0 < k) (x : (EuclideanSpace ℝ (Fin 2))) :
    OMA.S_mo_442265.laplacian (fun x : (EuclideanSpace ℝ (Fin 2)) => u k ‖x‖) x + Real.exp (u k ‖x‖) = 0 := by
  unfold OMA.S_mo_442265.laplacian
  simp only [fderiv_G_apply k hk]
  rw [exp_u k hk, Fin.sum_univ_two]
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  simp [EuclideanSpace.inner_single_right, hn]
  have hpos : 0 < 1 + k * (x 0 ^ 2 + x 1 ^ 2) := by positivity
  field_simp
  ring


lemma ball_int (k : ℝ) (hk : 0 < k) (r : ℝ) (hr : 0 < r) :
    ∫ x in Metric.ball (0 : (EuclideanSpace ℝ (Fin 2))) r, Real.exp (u k ‖x‖) =
      2 * volume.real (Metric.ball (0 : (EuclideanSpace ℝ (Fin 2))) 1) * (4 - 4 / (1 + k * r ^ 2)) := by
  have h1 : ∫ x in Metric.ball (0 : (EuclideanSpace ℝ (Fin 2))) r, Real.exp (u k ‖x‖) =
      ∫ x : (EuclideanSpace ℝ (Fin 2)), (Set.Iio r).indicator (fun t => Real.exp (u k t)) ‖x‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1; funext x
    simp only [Set.indicator, Metric.mem_ball, dist_zero_right, Set.mem_Iio]
  rw [h1, integral_fun_norm_addHaar volume (fun t => (Set.Iio r).indicator (fun t => Real.exp (u k t)) t)]
  rw [finrank_euclideanSpace_fin]
  have h2 : ∫ y in Set.Ioi (0:ℝ), y ^ (2 - 1) • (Set.Iio r).indicator (fun t => Real.exp (u k t)) y =
      ∫ y in (0:ℝ)..r, y * (8 * k / (1 + k * y ^ 2) ^ 2) := by
    rw [intervalIntegral.integral_of_le hr.le]
    have : (fun y => y ^ (2 - 1) • (Set.Iio r).indicator (fun t => Real.exp (u k t)) y) =
        (Set.Iio r).indicator (fun y => y * (8 * k / (1 + k * y ^ 2) ^ 2)) := by
      funext y; simp only [Set.indicator]; split_ifs <;> simp [exp_u k hk]
    rw [this, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.Iio_inter_Ioi]
    exact integral_Ioc_eq_integral_Ioo.symm
  rw [h2]
  have h3 : ∫ y in (0:ℝ)..r, y * (8 * k / (1 + k * y ^ 2) ^ 2) = 4 - 4 / (1 + k * r ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => -4 * (1 + k * y ^ 2)⁻¹)]
    · simp
      rw [div_eq_mul_inv]
      ring
    · intro y _
      have hp : 0 < 1 + k * y ^ 2 := by positivity
      have h4 : HasDerivAt (fun y : ℝ => 1 + k * y ^ 2) (k * (2 * y)) y := by
        simpa using ((hasDerivAt_pow 2 y).const_mul k).const_add 1
      have h5 := (h4.fun_inv hp.ne').const_mul (-4)
      have h6 : y * (8 * k / (1 + k * y ^ 2) ^ 2) = -4 * (-(k * (2 * y)) / (1 + k * y ^ 2) ^ 2) := by
        ring
      rw [h6]
      exact h5
    · apply Continuous.intervalIntegrable
      apply Continuous.mul continuous_id
      apply Continuous.div continuous_const (by fun_prop)
      intro y; positivity
  rw [h3]
  simp [smul_eq_mul]
  ring

lemma sphere_int (k : ℝ) (hk : 0 < k) (r : ℝ) (hr : 0 < r) :
    OMA.S_mo_442265.sphereIntegral r (fun x => ‖fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin 2)) => u k ‖x‖) x‖) =
      2 * volume.real (Metric.ball (0 : (EuclideanSpace ℝ (Fin 2))) 1) * (4 - 4 / (1 + k * r ^ 2)) := by
  unfold OMA.S_mo_442265.sphereIntegral
  have hc : ∀ v : Metric.sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1,
      ‖fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin 2)) => u k ‖x‖) (r • (v : (EuclideanSpace ℝ (Fin 2))))‖ = 4 * k * r / (1 + k * r ^ 2) := by
    intro v
    have hv : ‖(v : (EuclideanSpace ℝ (Fin 2)))‖ = 1 := by simp
    rw [norm_fderiv_U k hk, norm_smul, hv, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  simp only [hc, integral_const, smul_eq_mul]
  rw [measureReal_def, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, measureReal_def]
  rw [ENNReal.toReal_mul]
  simp
  have hp : 0 < 1 + k * r ^ 2 := by positivity
  field_simp
  ring

end OMA.Sol442265

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442265.main) := by
  intro h
  have hk1 : (0:ℝ) < 1 / 2 := by norm_num
  have hk2 : (0:ℝ) < 2 := by norm_num
  have hb : OMA.Sol442265.u 2 1 = OMA.Sol442265.u (1 / 2) 1 := by
    apply Real.exp_injective
    rw [OMA.Sol442265.exp_u 2 hk2, OMA.Sol442265.exp_u (1 / 2) hk1]
    norm_num
  have H := h 2 le_rfl 1 one_pos (OMA.Sol442265.u (1 / 2)) (OMA.Sol442265.u 2)
    (OMA.Sol442265.contDiff_U _ hk1).contDiffOn
    (OMA.Sol442265.contDiff_U _ hk1 (m := 0)).continuous.continuousOn
    (OMA.Sol442265.anti_u _ hk1 1)
    (fun x _ => OMA.Sol442265.lap_U _ hk1 x)
    (OMA.Sol442265.contDiff_U _ hk2).contDiffOn
    (OMA.Sol442265.contDiff_U _ hk2 (m := 0)).continuous.continuousOn
    (OMA.Sol442265.anti_u _ hk2 1)
    (fun r hr => le_of_eq ((OMA.Sol442265.sphere_int 2 hk2 r hr.1).trans
      (OMA.Sol442265.ball_int 2 hk2 r hr.1).symm))
    hb
  rcases H with H | H
  · have h5 := H (1 / 2) ⟨by norm_num, by norm_num⟩
    have h6 := Real.exp_le_exp.mpr h5
    rw [OMA.Sol442265.exp_u 2 hk2, OMA.Sol442265.exp_u (1 / 2) hk1] at h6
    norm_num at h6
  · rw [OMA.Sol442265.ball_int 2 hk2 1 one_pos, OMA.Sol442265.ball_int (1 / 2) hk1 1 one_pos] at H
    have hV : 0 < volume.real (Metric.ball (0 : (EuclideanSpace ℝ (Fin 2))) 1) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    norm_num at H
    nlinarith
