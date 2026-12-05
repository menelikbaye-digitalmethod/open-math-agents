import OMAStatements.S_mo_226552
import Mathlib

open OMA.S_mo_226552

abbrev mo226552_E := EuclideanSpace ℝ (Fin 2)

noncomputable def mo226552_e0 : mo226552_E := EuclideanSpace.single 0 1
noncomputable def mo226552_e1 : mo226552_E := EuclideanSpace.single 1 1

noncomputable def mo226552_G (v : mo226552_E) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

noncomputable def mo226552_F (v : mo226552_E) : ℝ := mo226552_G v - inner ℝ mo226552_e0 v

theorem mo226552_G_pos (v : mo226552_E) : 0 < mo226552_G v := Real.sqrt_pos.2 (by positivity)

theorem mo226552_G_sq (v : mo226552_E) : mo226552_G v ^ 2 = 1 + ‖v‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem mo226552_e0_norm : ‖mo226552_e0‖ = 1 := by simp [mo226552_e0]

theorem mo226552_nsq (p q : ℝ) : ‖p • mo226552_e0 + q • mo226552_e1‖ ^ 2 = p ^ 2 + q ^ 2 := by
  rw [@norm_add_sq_real]
  simp [mo226552_e0, mo226552_e1, norm_smul, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left]

theorem mo226552_hasFDerivAt_G (x : mo226552_E) :
    HasFDerivAt mo226552_G ((2 * mo226552_G x)⁻¹ • ((2 : ℕ) • innerSL ℝ x)) x := by
  have h1 : HasFDerivAt (fun v : mo226552_E => 1 + ‖v‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have := h1.sqrt (by positivity)
  rw [one_div] at this
  exact this

theorem mo226552_fderiv_F :
    fderiv ℝ mo226552_F = fun x => (2 * mo226552_G x)⁻¹ • ((2 : ℕ) • innerSL ℝ x) -
      innerSL ℝ mo226552_e0 := by
  funext x
  have h := (mo226552_hasFDerivAt_G x).sub (innerSL ℝ mo226552_e0).hasFDerivAt
  exact h.fderiv

theorem mo226552_hess (x w : mo226552_E) (hw : w ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ mo226552_F) x w w := by
  have hG := mo226552_G_pos x
  have hc := (hasDerivAt_inv (show (2 * mo226552_G x) ≠ 0 by positivity)).comp_hasFDerivAt x
    ((mo226552_hasFDerivAt_G x).const_mul 2)
  let M : mo226552_E →L[ℝ] mo226552_E →L[ℝ] ℝ := (2 : ℕ) • innerSL ℝ
  have hM : HasFDerivAt (fun y => M y) M x := M.hasFDerivAt
  have h := (hc.smul hM).sub_const (innerSL ℝ mo226552_e0)
  have e : fderiv ℝ mo226552_F = (fun x => (((fun y : ℝ => y⁻¹) ∘ fun y => 2 * mo226552_G y) •
      fun y => M y) x - innerSL ℝ mo226552_e0) := by
    rw [mo226552_fderiv_F]; funext y; simp [M]
  rw [e, h.fderiv]
  simp only [M, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  have hb : 0 < ‖w‖ ^ 2 := by positivity
  have hcs : inner ℝ x w ^ 2 ≤ ‖x‖ ^ 2 * ‖w‖ ^ 2 := by
    have := abs_real_inner_le_norm x w
    have h0 := abs_nonneg (inner ℝ x w)
    calc inner ℝ x w ^ 2 = |inner ℝ x w| ^ 2 := (sq_abs _).symm
      _ ≤ (‖x‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ h0 this 2
      _ = _ := by ring
  have hsq := mo226552_G_sq x
  have i1 : ((innerSL ℝ) w) w = ‖w‖ ^ 2 := by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have i2 : ((innerSL ℝ) x) w = inner ℝ x w := innerSL_apply_apply _ _ _
  rw [Function.comp_apply, i1, i2]
  set g := mo226552_G x
  set a := inner ℝ x w
  set b := ‖w‖ ^ 2
  have key : (2 * g)⁻¹ * (2 * b) +
      -((2 * g) ^ 2)⁻¹ * (2 * ((2 * g)⁻¹ * (2 * a))) * (2 * a) =
      (b * g ^ 2 - a ^ 2) / g ^ 3 := by
    field_simp
    ring
  rw [key]
  apply div_pos _ (by positivity)
  nlinarith

theorem mo226552_F_pos (v : mo226552_E) : 0 < mo226552_F v := by
  have h1 := real_inner_le_norm mo226552_e0 v
  rw [mo226552_e0_norm, one_mul] at h1
  have h2 : ‖v‖ < mo226552_G v := by
    rw [mo226552_G, Real.lt_sqrt (norm_nonneg _)]; linarith
  unfold mo226552_F; linarith

theorem mo226552_convex : ConvexOn ℝ Set.univ mo226552_F := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hlin : inner ℝ mo226552_e0 (a • x + b • y) =
      a * inner ℝ mo226552_e0 x + b * inner ℝ mo226552_e0 y := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hG : mo226552_G (a • x + b • y) ≤ a * mo226552_G x + b * mo226552_G y := by
    set p := ‖x‖
    set q := ‖y‖
    have hn : ‖a • x + b • y‖ ≤ a * p + b * q := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * p + b * q := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hp : 0 ≤ p := norm_nonneg _
    have hq : 0 ≤ q := norm_nonneg _
    have s1 := mo226552_G_sq x
    have s2 := mo226552_G_sq y
    have g1 := (mo226552_G_pos x).le
    have g2 := (mo226552_G_pos y).le
    have hprod : 1 + p * q ≤ mo226552_G x * mo226552_G y := by
      have : (1 + p * q) ^ 2 ≤ (mo226552_G x * mo226552_G y) ^ 2 := by
        rw [mul_pow, s1, s2]; nlinarith [sq_nonneg (p - q)]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 this
    rw [mo226552_G, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h0 : 0 ≤ ‖a • x + b • y‖ := norm_nonneg _
    have : ‖a • x + b • y‖ ^ 2 ≤ (a * p + b * q) ^ 2 := pow_le_pow_left₀ h0 hn 2
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg ha hb]
  unfold mo226552_F
  rw [hlin, smul_eq_mul, smul_eq_mul]
  linarith

theorem mo226552_inf : (⨅ v, mo226552_F v) = 0 := by
  have hbdd : BddBelow (Set.range mo226552_F) := ⟨0, by rintro _ ⟨v, rfl⟩; exact (mo226552_F_pos v).le⟩
  apply le_antisymm
  · apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨t, ht⟩ := exists_gt (1 / ε)
    have ht0 : 0 < t := lt_trans (by positivity) ht
    have hv : mo226552_F (t • mo226552_e0) < ε := by
      unfold mo226552_F mo226552_G
      rw [norm_smul, mo226552_e0_norm, Real.norm_of_nonneg ht0.le, inner_smul_right,
        real_inner_self_eq_norm_sq, mo226552_e0_norm]
      have hs : t < Real.sqrt (1 + (t * 1) ^ 2) := by
        rw [Real.lt_sqrt ht0.le]; nlinarith
      have hs2 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + (t * 1) ^ 2)
      have : (Real.sqrt (1 + (t * 1) ^ 2) - t) * (Real.sqrt (1 + (t * 1) ^ 2) + t) = 1 := by
        nlinarith
      have h1 : 1 / ε < t := ht
      rw [div_lt_iff₀ hε] at h1
      nlinarith
    have := ciInf_le hbdd (t • mo226552_e0)
    linarith
  · exact le_ciInf fun v => (mo226552_F_pos v).le

noncomputable def mo226552_x (k : ℕ) : mo226552_E :=
  ((k : ℝ) ^ 2 + 3 / 4) • mo226552_e0 + (k : ℝ) • mo226552_e1

theorem mo226552_Gx (k : ℕ) : mo226552_G (mo226552_x k) = (k : ℝ) ^ 2 + 5 / 4 := by
  rw [mo226552_G, mo226552_x, mo226552_nsq]
  rw [show 1 + (((k : ℝ) ^ 2 + 3 / 4) ^ 2 + (k : ℝ) ^ 2) = ((k : ℝ) ^ 2 + 5 / 4) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

theorem mo226552_Fx (k : ℕ) : mo226552_F (mo226552_x k) = 1 / 2 := by
  rw [mo226552_F, mo226552_Gx, mo226552_x]
  simp [mo226552_e0, mo226552_e1, inner_add_right, inner_smul_right,
    EuclideanSpace.inner_single_left]
  ring

theorem mo226552_grad :
    Filter.Tendsto (fun k => ‖fderiv ℝ mo226552_F (mo226552_x k)‖) Filter.atTop (nhds 0) := by
  have hform : ∀ k, fderiv ℝ mo226552_F (mo226552_x k) =
      innerSL ℝ ((-(1 / 2) / ((k : ℝ) ^ 2 + 5 / 4)) • mo226552_e0 +
        ((k : ℝ) / ((k : ℝ) ^ 2 + 5 / 4)) • mo226552_e1) := by
    intro k
    rw [mo226552_fderiv_F]
    simp only [mo226552_Gx]
    ext w
    simp only [mo226552_x, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, inner_add_left, inner_smul_left,
      Nat.cast_ofNat, RCLike.conj_to_real]
    have hpos : (0 : ℝ) < (k : ℝ) ^ 2 + 5 / 4 := by positivity
    field_simp
    ring
  have hbound : ∀ k : ℕ, ‖fderiv ℝ mo226552_F (mo226552_x k)‖ ≤ Real.sqrt (1 / ((k : ℝ) + 1)) := by
    intro k
    rw [hform, innerSL_apply_norm]
    have := Real.abs_le_sqrt (x := ‖(-(1 / 2) / ((k : ℝ) ^ 2 + 5 / 4)) • mo226552_e0 +
        ((k : ℝ) / ((k : ℝ) ^ 2 + 5 / 4)) • mo226552_e1‖) (y := 1 / ((k : ℝ) + 1)) (by
      rw [mo226552_nsq, div_pow, div_pow, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [sq_nonneg ((k : ℝ) ^ 2 - k), sq_nonneg (k : ℝ), mul_nonneg hk (sq_nonneg (k : ℝ))])
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  have ht : Filter.Tendsto (fun k : ℕ => Real.sqrt (1 / ((k : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).sqrt
    rwa [Real.sqrt_zero] at this
  exact squeeze_zero (fun _ => norm_nonneg _) hbound ht

/-- Counterexample in dimension 2: `F v = √(1 + ‖v‖²) - v₀` is smooth, positive, convex with
positive definite Hessian, and has infimum 0 (along the positive first axis). Along
`x k = (k² + 3/4, k)` it is constantly `1/2` while its gradient tends to 0. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_226552.main) := by
  intro H
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) mo226552_F := by
    unfold mo226552_F mo226552_G
    exact ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun v => by positivity)).sub
      (innerSL ℝ mo226552_e0).contDiff
  have := H 2 mo226552_F mo226552_x hsmooth mo226552_convex mo226552_F_pos
    (fun v w hw => mo226552_hess v w hw) mo226552_grad
    (fun k => by rw [mo226552_Fx, mo226552_Fx])
  rw [mo226552_inf] at this
  simp only [mo226552_Fx] at this
  have := tendsto_nhds_unique this tendsto_const_nhds
  norm_num at this
