import OMAStatements.S_mo_475420

open MeasureTheory Metric OMA.S_mo_475420
open scoped ContDiff

section MO475420

private noncomputable def e0 : E :=
  EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private noncomputable def aSeq (k : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (k + 1)

private noncomputable def rad (k : ℕ) : ℝ :=
  aSeq k / 4

private noncomputable def center (k : ℕ) : E :=
  (1 - aSeq k) • e0

private noncomputable def midpt (k : ℕ) : E :=
  (1 - (2 / 3 : ℝ) * aSeq k) • e0

private def mSeq (k : ℕ) : ℕ :=
  2 ^ (k + 2)

private noncomputable def eps (k : ℕ) : ℝ :=
  rad k * (2 : ℝ)⁻¹ ^ mSeq k

private lemma aSeq_pos (k : ℕ) : 0 < aSeq k := by
  unfold aSeq; positivity

private lemma aSeq_le_half (k : ℕ) : aSeq k ≤ 1 / 2 := by
  unfold aSeq
  have h : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
  simpa using h

private lemma aSeq_antitone {j k : ℕ} (hjk : j ≤ k) : aSeq k ≤ aSeq j := by
  unfold aSeq
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hjk 1)

private lemma aSeq_lt_step {j k : ℕ} (hjk : j < k) : 2 * aSeq k ≤ aSeq j := by
  have hk : j + 1 ≤ k := hjk
  have h1 : aSeq k ≤ aSeq (j + 1) := aSeq_antitone hk
  have h2 : aSeq (j + 1) = aSeq j / 2 := by
    unfold aSeq
    rw [pow_succ]
    ring
  linarith

private lemma rad_pos (k : ℕ) : 0 < rad k := by
  unfold rad
  have := aSeq_pos k
  positivity

private lemma mSeq_pos (k : ℕ) : 0 < mSeq k := by
  unfold mSeq; positivity

private lemma eps_pos (k : ℕ) : 0 < eps k := by
  unfold eps
  have := rad_pos k
  positivity

private lemma norm_center (k : ℕ) : ‖center k‖ = 1 - aSeq k := by
  unfold center
  rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_nonneg]
  linarith [aSeq_le_half k]

private lemma norm_midpt (k : ℕ) : ‖midpt k‖ = 1 - (2 / 3 : ℝ) * aSeq k := by
  unfold midpt
  rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_nonneg]
  linarith [aSeq_le_half k]

private lemma closedBall_subset_unitDisk (k : ℕ) :
    closedBall (center k) (rad k) ⊆ unitDisk := by
  intro x hx
  rw [mem_closedBall, dist_eq_norm] at hx
  show x ∈ ball (0 : E) 1
  rw [mem_ball, dist_zero_right]
  have htri : ‖x‖ ≤ ‖x - center k‖ + ‖center k‖ := by
    simpa [sub_add_cancel] using norm_add_le (x - center k) (center k)
  rw [norm_center] at htri
  have ha := aSeq_pos k
  unfold rad at hx
  linarith

private lemma ball_subset_unitDisk (k : ℕ) :
    ball (center k) (rad k) ⊆ unitDisk :=
  ball_subset_closedBall.trans (closedBall_subset_unitDisk k)

private lemma center_mem_unitDisk (k : ℕ) : center k ∈ unitDisk :=
  ball_subset_unitDisk k (mem_ball_self (rad_pos k))

private lemma midpt_mem_unitDisk (k : ℕ) : midpt k ∈ unitDisk := by
  show midpt k ∈ ball (0 : E) 1
  rw [mem_ball, dist_zero_right, norm_midpt]
  linarith [aSeq_pos k]

private lemma balls_disjoint {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (ball (center j) (rad j)) (ball (center k) (rad k)) := by
  rw [Set.disjoint_left]
  intro x hxj hxk
  rw [mem_ball, dist_eq_norm] at hxj hxk
  have hdist : ‖center j - center k‖ = |aSeq k - aSeq j| := by
    unfold center
    rw [← sub_smul, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
    congr 1
    ring
  have htri : ‖center j - center k‖ < rad j + rad k := by
    have h1 : ‖center j - center k‖ ≤ ‖center j - x‖ + ‖x - center k‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (center j - x) (x - center k)
    rw [norm_sub_rev (center j) x] at h1
    linarith
  rw [hdist] at htri
  unfold rad at htri
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hstep := aSeq_lt_step hlt
    have habs : |aSeq k - aSeq j| = aSeq j - aSeq k := by
      rw [abs_of_nonpos (by linarith [aSeq_pos k])]
      ring
    linarith [aSeq_pos k]
  · have hstep := aSeq_lt_step hgt
    have habs : |aSeq k - aSeq j| = aSeq k - aSeq j := by
      rw [abs_of_nonneg (by linarith [aSeq_pos j])]
    linarith [aSeq_pos j]

private lemma midpt_not_mem_ball (k j : ℕ) : midpt k ∉ ball (center j) (rad j) := by
  rw [mem_ball, dist_eq_norm, not_lt]
  have hdist : ‖midpt k - center j‖ = |aSeq j - (2 / 3 : ℝ) * aSeq k| := by
    unfold midpt center
    rw [← sub_smul, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
    congr 1
    ring
  rw [hdist]
  unfold rad
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hstep := aSeq_lt_step hlt
    have hpos := aSeq_pos k
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hpos := aSeq_pos j
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hstep := aSeq_lt_step hgt
    have hpos := aSeq_pos j
    rw [abs_of_nonpos (by linarith)]
    linarith

private noncomputable def denom (k : ℕ) (x : E) : ℝ :=
  ‖x - center k‖ ^ 2 + eps k ^ 2

private lemma denom_pos (k : ℕ) (x : E) : 0 < denom k x := by
  unfold denom
  have := eps_pos k
  positivity

private noncomputable def logRatio (k : ℕ) : ℝ :=
  Real.log (rad k ^ 2 / eps k ^ 2)

private lemma logRatio_eq (k : ℕ) :
    logRatio k = 2 * (mSeq k : ℝ) * Real.log 2 := by
  unfold logRatio eps
  have hrad : rad k ≠ 0 := ne_of_gt (rad_pos k)
  have hpow : rad k ^ 2 / (rad k * (2 : ℝ)⁻¹ ^ mSeq k) ^ 2 = (2 : ℝ) ^ (2 * mSeq k) := by
    rw [mul_pow, inv_pow, inv_pow, ← pow_mul, mul_comm (mSeq k) 2]
    field_simp
  rw [hpow, Real.log_pow]
  push_cast
  ring

private lemma logRatio_pos (k : ℕ) : 0 < logRatio k := by
  rw [logRatio_eq]
  have hm : (0 : ℝ) < (mSeq k : ℝ) := Nat.cast_pos.mpr (mSeq_pos k)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  positivity

private noncomputable def arg (k : ℕ) (x : E) : ℝ :=
  (Real.log (rad k ^ 2) - Real.log (denom k x)) / logRatio k

private noncomputable def phi (k : ℕ) (x : E) : ℝ :=
  Real.smoothTransition (arg k x)

private lemma phi_nonneg (k : ℕ) (x : E) : 0 ≤ phi k x :=
  Real.smoothTransition.nonneg _

private lemma phi_le_one (k : ℕ) (x : E) : phi k x ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma phi_center (k : ℕ) : phi k (center k) = 1 := by
  unfold phi arg denom logRatio
  have hrad : rad k ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (rad_pos k))
  have heps : eps k ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (eps_pos k))
  have hlog : Real.log (rad k ^ 2 / eps k ^ 2) = Real.log (rad k ^ 2) - Real.log (eps k ^ 2) :=
    Real.log_div hrad heps
  have hpos : Real.log (rad k ^ 2 / eps k ^ 2) ≠ 0 := ne_of_gt (logRatio_pos k)
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]
  rw [← hlog, div_self hpos]
  exact Real.smoothTransition.one_of_one_le le_rfl

private lemma phi_eventuallyEq_zero_of_not_mem_ball {k : ℕ} {x : E}
    (hx : x ∉ ball (center k) (rad k)) :
    phi k =ᶠ[nhds x] (0 : E → ℝ) := by
  rw [mem_ball, dist_eq_norm, not_lt] at hx
  let U : Set E := {y : E | rad k ^ 2 < denom k y}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
  have hxU : x ∈ U := by
    show rad k ^ 2 < ‖x - center k‖ ^ 2 + eps k ^ 2
    have hsq : rad k ^ 2 ≤ ‖x - center k‖ ^ 2 :=
      pow_le_pow_left₀ (rad_pos k).le hx 2
    have heps : 0 < eps k ^ 2 := pow_pos (eps_pos k) 2
    linarith
  filter_upwards [hU_open.mem_nhds hxU] with y hy
  show phi k y = 0
  unfold phi arg
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (logRatio_pos k).le
  have hlog : Real.log (rad k ^ 2) ≤ Real.log (denom k y) :=
    Real.log_le_log (pow_pos (rad_pos k) 2) hy.le
  linarith

private lemma phi_eq_zero_of_not_mem_ball {k : ℕ} {x : E}
    (hx : x ∉ ball (center k) (rad k)) : phi k x = 0 :=
  (phi_eventuallyEq_zero_of_not_mem_ball hx).eq_of_nhds

private lemma fderiv_phi_eq_zero_of_not_mem_ball {k : ℕ} {x : E}
    (hx : x ∉ ball (center k) (rad k)) : fderiv ℝ (phi k) x = 0 := by
  rw [(phi_eventuallyEq_zero_of_not_mem_ball hx).fderiv_eq]
  simp

private lemma contDiff_denom (k : ℕ) : ContDiff ℝ ∞ (denom k) := by
  unfold denom
  exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const

private lemma contDiff_arg (k : ℕ) : ContDiff ℝ ∞ (arg k) := by
  unfold arg
  exact (contDiff_const.sub ((contDiff_denom k).log (fun x => ne_of_gt (denom_pos k x)))).div_const _

private lemma contDiff_phi (k : ℕ) : ContDiff ℝ ∞ (phi k) :=
  Real.smoothTransition.contDiff.comp (contDiff_arg k)

private lemma hasFDerivAt_arg (k : ℕ) (x : E) :
    HasFDerivAt (arg k)
      ((-(logRatio k)⁻¹ * (denom k x)⁻¹ * 2) • innerSL ℝ (x - center k)) x := by
  have hsub : HasFDerivAt (fun y : E => y - center k) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const (center k)
  have hsq : HasFDerivAt (fun y : E => ‖y - center k‖ ^ 2)
      (2 • (innerSL ℝ (x - center k)).comp (ContinuousLinearMap.id ℝ E)) x :=
    hsub.norm_sq
  have hden : HasFDerivAt (denom k) (2 • innerSL ℝ (x - center k)) x := by
    have h := hsq.add_const (eps k ^ 2)
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have hlog : HasFDerivAt (fun y => Real.log (denom k y))
      ((denom k x)⁻¹ • (2 • innerSL ℝ (x - center k))) x :=
    hden.log (ne_of_gt (denom_pos k x))
  have hnum : HasFDerivAt (fun y => Real.log (rad k ^ 2) - Real.log (denom k y))
      (-((denom k x)⁻¹ • (2 • innerSL ℝ (x - center k)))) x := by
    have h := (hasFDerivAt_const (Real.log (rad k ^ 2)) x).fun_sub hlog
    simpa only [zero_sub] using h
  have hdiv := hnum.mul_const (logRatio k)⁻¹
  have heq : arg k = fun y => (Real.log (rad k ^ 2) - Real.log (denom k y)) * (logRatio k)⁻¹ := by
    funext y
    simp only [arg, div_eq_mul_inv]
  have hL : (logRatio k)⁻¹ • -((denom k x)⁻¹ • (2 • innerSL ℝ (x - center k))) =
      (-(logRatio k)⁻¹ * (denom k x)⁻¹ * 2) • innerSL ℝ (x - center k) := by
    apply ContinuousLinearMap.ext
    intro v
    simp
    ring
  rw [heq, ← hL]
  exact hdiv

private lemma smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) := by
    have h1 : ContDiff ℝ (1 : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    exact h1.continuous_deriv le_rfl
  have hcs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
    intro t ht
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · have hev : Real.smoothTransition =ᶠ[nhds t] (0 : ℝ → ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      exact ht (by rw [hev.deriv_eq]; simp)
    · have hev : Real.smoothTransition =ᶠ[nhds t] (fun _ => (1 : ℝ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      exact ht (by rw [hev.deriv_eq]; simp)
  rcases hcs.exists_bound_of_continuous hcont with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  exact (hM t).trans (le_max_left _ _)

private lemma norm_fderiv_phi_sq_le {M : ℝ}
    (hM : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M) (k : ℕ) (x : E) :
    ‖fderiv ℝ (phi k) x‖ ^ 2 ≤
      (M / ((mSeq k : ℝ) * Real.log 2)) ^ 2 * (‖x - center k‖ ^ 2 / (denom k x) ^ 2) := by
  have hst : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (arg k x)) (arg k x) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (arg k x)).hasDerivAt
  have hphi : HasFDerivAt (phi k)
      (deriv Real.smoothTransition (arg k x) •
        ((-(logRatio k)⁻¹ * (denom k x)⁻¹ * 2) • innerSL ℝ (x - center k))) x :=
    hst.comp_hasFDerivAt x (hasFDerivAt_arg k x)
  rw [hphi.fderiv, norm_smul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, Real.norm_eq_abs]
  have hlr : 0 < logRatio k := logRatio_pos k
  have hden : 0 < denom k x := denom_pos k x
  have habs : |-(logRatio k)⁻¹ * (denom k x)⁻¹ * 2| = 2 / logRatio k * (denom k x)⁻¹ := by
    rw [show -(logRatio k)⁻¹ * (denom k x)⁻¹ * 2 = -(2 / logRatio k * (denom k x)⁻¹) by ring,
      abs_neg, abs_of_pos (by positivity)]
  rw [habs]
  have h2lr : 2 / logRatio k = 1 / ((mSeq k : ℝ) * Real.log 2) := by
    rw [logRatio_eq]
    have hm : (mSeq k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mSeq_pos k).ne'
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp
  rw [h2lr]
  have hm : (0 : ℝ) < (mSeq k : ℝ) := Nat.cast_pos.mpr (mSeq_pos k)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hle : |deriv Real.smoothTransition (arg k x)| *
      (1 / ((mSeq k : ℝ) * Real.log 2) * (denom k x)⁻¹ * ‖x - center k‖) ≤
      M * (1 / ((mSeq k : ℝ) * Real.log 2) * (denom k x)⁻¹ * ‖x - center k‖) :=
    mul_le_mul_of_nonneg_right (hM _) (by positivity)
  calc
    (|deriv Real.smoothTransition (arg k x)| *
        (1 / ((mSeq k : ℝ) * Real.log 2) * (denom k x)⁻¹ * ‖x - center k‖)) ^ 2
        ≤ (M * (1 / ((mSeq k : ℝ) * Real.log 2) * (denom k x)⁻¹ * ‖x - center k‖)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    _ = (M / ((mSeq k : ℝ) * Real.log 2)) ^ 2 * (‖x - center k‖ ^ 2 / (denom k x) ^ 2) := by
      ring

private lemma volume_ball_toReal (c : E) {r : ℝ} (hr : 0 ≤ r) :
    (volume (ball c r)).toReal = r ^ 2 * (volume (ball (0 : E) 1)).toReal := by
  rw [Measure.addHaar_ball volume c hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

private lemma dyadic_integral_bound (c : E) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∫ x in ball c ((2 : ℝ) ^ n * ε), ‖x - c‖ ^ 2 / (‖x - c‖ ^ 2 + ε ^ 2) ^ 2 ≤
      (4 * (n : ℝ) + 1) * (volume (ball (0 : E) 1)).toReal := by
  let f : E → ℝ := fun x => ‖x - c‖ ^ 2 / (‖x - c‖ ^ 2 + ε ^ 2) ^ 2
  have hf_cont : Continuous f := by
    refine ((continuous_id.sub continuous_const).norm.pow 2).div
      ((((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).pow 2) ?_
    intro x
    positivity
  have hf_int : ∀ R : ℝ, IntegrableOn f (ball c R) := fun R =>
    (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set
      ball_subset_closedBall
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add, one_mul]
    have hconst : IntegrableOn (fun _ : E => (ε ^ 2)⁻¹) (ball c ε) :=
      integrableOn_const (measure_ball_lt_top.ne)
    have hpt : ∀ x ∈ ball c ε, f x ≤ (ε ^ 2)⁻¹ := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      show ‖x - c‖ ^ 2 / (‖x - c‖ ^ 2 + ε ^ 2) ^ 2 ≤ (ε ^ 2)⁻¹
      have h1 : ‖x - c‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
      have h2 : ε ^ 2 ≤ ‖x - c‖ ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      have h3 : (ε ^ 2) ^ 2 ≤ (‖x - c‖ ^ 2 + ε ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      rw [div_le_iff₀ (by positivity)]
      calc
        ‖x - c‖ ^ 2 ≤ ε ^ 2 := h1
        _ = (ε ^ 2)⁻¹ * (ε ^ 2) ^ 2 := by field_simp
        _ ≤ (ε ^ 2)⁻¹ * (‖x - c‖ ^ 2 + ε ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
    have hmono := setIntegral_mono_on (hf_int ε) hconst isOpen_ball.measurableSet hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_ball_toReal c hε.le] at hmono
    have heq : ε ^ 2 * (volume (ball (0 : E) 1)).toReal * (ε ^ 2)⁻¹ =
        (volume (ball (0 : E) 1)).toReal := by
      have : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
      field_simp
    linarith
  | succ n ih =>
    let r1 : ℝ := (2 : ℝ) ^ n * ε
    let r2 : ℝ := (2 : ℝ) ^ (n + 1) * ε
    have hr1 : 0 < r1 := by positivity
    have hr2 : 0 < r2 := by positivity
    have hr12 : r1 ≤ r2 := by
      dsimp only [r1, r2]
      rw [pow_succ]
      nlinarith
    have hsub : ball c r1 ⊆ ball c r2 := ball_subset_ball hr12
    have hunion : ball c r2 = ball c r1 ∪ (ball c r2 \ ball c r1) :=
      (Set.union_sdiff_cancel hsub).symm
    have hsplit : ∫ x in ball c r2, f x =
        (∫ x in ball c r1, f x) + ∫ x in ball c r2 \ ball c r1, f x := by
      conv_lhs => rw [hunion]
      exact setIntegral_union disjoint_sdiff_self_right
        (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
        (hf_int r1) ((hf_int r2).mono_set Set.sdiff_subset)
    have hann : ∫ x in ball c r2 \ ball c r1, f x ≤ 4 * (volume (ball (0 : E) 1)).toReal := by
      have hfin : volume (ball c r2 \ ball c r1) < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top
      have hconst : IntegrableOn (fun _ : E => (r1 ^ 2)⁻¹) (ball c r2 \ ball c r1) :=
        integrableOn_const hfin.ne
      have hpt : ∀ x ∈ ball c r2 \ ball c r1, f x ≤ (r1 ^ 2)⁻¹ := by
        intro x hx
        have hge : r1 ≤ ‖x - c‖ := by
          have := hx.2
          rw [mem_ball, dist_eq_norm, not_lt] at this
          exact this
        show ‖x - c‖ ^ 2 / (‖x - c‖ ^ 2 + ε ^ 2) ^ 2 ≤ (r1 ^ 2)⁻¹
        have hpos : 0 < ‖x - c‖ := lt_of_lt_of_le hr1 hge
        have h1 : r1 ^ 2 ≤ ‖x - c‖ ^ 2 := pow_le_pow_left₀ hr1.le hge 2
        have h2 : (‖x - c‖ ^ 2) ^ 2 ≤ (‖x - c‖ ^ 2 + ε ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)) 2
        rw [div_le_iff₀ (by positivity)]
        calc
          ‖x - c‖ ^ 2 = (‖x - c‖ ^ 2)⁻¹ * (‖x - c‖ ^ 2) ^ 2 := by
            have : ‖x - c‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
            field_simp
          _ ≤ (r1 ^ 2)⁻¹ * (‖x - c‖ ^ 2) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact inv_anti₀ (by positivity) h1
          _ ≤ (r1 ^ 2)⁻¹ * (‖x - c‖ ^ 2 + ε ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      have hmono := setIntegral_mono_on ((hf_int r2).mono_set Set.sdiff_subset) hconst
        (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet) hpt
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono
      have hvol : (volume (ball c r2 \ ball c r1)).toReal ≤
          r2 ^ 2 * (volume (ball (0 : E) 1)).toReal := by
        rw [← volume_ball_toReal c hr2.le]
        exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.sdiff_subset)
      have hr2_eq : r2 ^ 2 = 4 * r1 ^ 2 := by
        dsimp only [r1, r2]
        rw [pow_succ]
        ring
      calc
        ∫ x in ball c r2 \ ball c r1, f x
            ≤ (volume (ball c r2 \ ball c r1)).toReal * (r1 ^ 2)⁻¹ := hmono
        _ ≤ (r2 ^ 2 * (volume (ball (0 : E) 1)).toReal) * (r1 ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hvol (by positivity)
        _ = 4 * (volume (ball (0 : E) 1)).toReal := by
          rw [hr2_eq]
          have : r1 ^ 2 ≠ 0 := pow_ne_zero 2 hr1.ne'
          field_simp
    rw [hsplit]
    push_cast
    linarith

private noncomputable def energy (k : ℕ) (x : E) : ℝ :=
  (phi k x) ^ 2 + ‖fderiv ℝ (phi k) x‖ ^ 2

private lemma energy_nonneg (k : ℕ) (x : E) : 0 ≤ energy k x := by
  unfold energy; positivity

private lemma energy_eq_zero_of_not_mem_ball {k : ℕ} {x : E}
    (hx : x ∉ ball (center k) (rad k)) : energy k x = 0 := by
  unfold energy
  rw [phi_eq_zero_of_not_mem_ball hx, fderiv_phi_eq_zero_of_not_mem_ball hx]
  simp

private lemma continuous_fderiv_phi (k : ℕ) : Continuous (fderiv ℝ (phi k)) :=
  (contDiff_phi k).continuous_fderiv (by simp)

private lemma continuous_energy (k : ℕ) : Continuous (energy k) := by
  unfold energy
  have h1 : Continuous (phi k) := (contDiff_phi k).continuous
  have h2 : Continuous (fun x => ‖fderiv ℝ (phi k) x‖) :=
    (@Continuous.norm E (E →L[ℝ] ℝ) _ _ _) (continuous_fderiv_phi k)
  exact (h1.pow 2).add (h2.pow 2)

private lemma integrableOn_energy (k : ℕ) : IntegrableOn (energy k) unitDisk :=
  ((continuous_energy k).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : E) 1)).mono_set ball_subset_closedBall

private lemma integral_energy_eq_ball (k : ℕ) :
    ∫ x in unitDisk, energy k x = ∫ x in ball (center k) (rad k), energy k x := by
  have h1 : ∫ x in unitDisk, energy k x = ∫ x, energy k x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      energy_eq_zero_of_not_mem_ball fun hb => hx (ball_subset_unitDisk k hb)
  have h2 : ∫ x in ball (center k) (rad k), energy k x = ∫ x, energy k x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      energy_eq_zero_of_not_mem_ball hx
  rw [h1, h2]

private lemma summable_integral_energy :
    Summable (fun k : ℕ => ∫ x in unitDisk, energy k x) := by
  rcases smoothTransition_deriv_bound with ⟨M, _, hM⟩
  let V : ℝ := (volume (ball (0 : E) 1)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let C : ℝ := V + 5 * (M / Real.log 2) ^ 2 * V
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_nonneg_of_le
    (fun k => setIntegral_nonneg isOpen_ball.measurableSet (fun x _ => energy_nonneg k x))
    (fun k => ?_)
    (summable_geometric_two.mul_left C)
  rw [integral_energy_eq_ball]
  have hphi_int : IntegrableOn (fun x => (phi k x) ^ 2) (ball (center k) (rad k)) :=
    (((contDiff_phi k).continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (center k) (rad k))).mono_set ball_subset_closedBall
  have hgrad_cont : Continuous (fun x => ‖fderiv ℝ (phi k) x‖ ^ 2) :=
    ((@Continuous.norm E (E →L[ℝ] ℝ) _ _ _) (continuous_fderiv_phi k)).pow 2
  have hgrad_int : IntegrableOn (fun x => ‖fderiv ℝ (phi k) x‖ ^ 2) (ball (center k) (rad k)) :=
    (hgrad_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (center k) (rad k))).mono_set ball_subset_closedBall
  have hadd : ∫ x in ball (center k) (rad k), energy k x =
      (∫ x in ball (center k) (rad k), (phi k x) ^ 2) +
        ∫ x in ball (center k) (rad k), ‖fderiv ℝ (phi k) x‖ ^ 2 :=
    integral_add hphi_int hgrad_int
  rw [hadd]
  have hpart1 : ∫ x in ball (center k) (rad k), (phi k x) ^ 2 ≤ V * (2 : ℝ)⁻¹ ^ k := by
    have hconst : IntegrableOn (fun _ : E => (1 : ℝ)) (ball (center k) (rad k)) :=
      integrableOn_const measure_ball_lt_top.ne
    have hpt : ∀ x ∈ ball (center k) (rad k), (phi k x) ^ 2 ≤ 1 := fun x _ => by
      have h0 := phi_nonneg k x
      have h1 := phi_le_one k x
      nlinarith
    have hmono := setIntegral_mono_on hphi_int hconst isOpen_ball.measurableSet hpt
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      volume_ball_toReal (center k) (rad_pos k).le] at hmono
    have hrad_le : rad k ^ 2 ≤ (2 : ℝ)⁻¹ ^ k := by
      unfold rad aSeq
      have h0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
      have hp : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ k :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)
      have h1 : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 :=
        (aSeq_le_half k).trans (by norm_num)
      nlinarith
    calc
      ∫ x in ball (center k) (rad k), (phi k x) ^ 2 ≤ rad k ^ 2 * V := hmono
      _ ≤ (2 : ℝ)⁻¹ ^ k * V := mul_le_mul_of_nonneg_right hrad_le hV
      _ = V * (2 : ℝ)⁻¹ ^ k := mul_comm _ _
  have hpart2 : ∫ x in ball (center k) (rad k), ‖fderiv ℝ (phi k) x‖ ^ 2 ≤
      (5 * (M / Real.log 2) ^ 2 * V) * (2 : ℝ)⁻¹ ^ k := by
    let fk : E → ℝ := fun x => ‖x - center k‖ ^ 2 / (denom k x) ^ 2
    have hfk_cont : Continuous fk := by
      refine ((continuous_id.sub continuous_const).norm.pow 2).div
        ((contDiff_denom k).continuous.pow 2) (fun x => pow_ne_zero 2 (denom_pos k x).ne')
    have hfk_int : IntegrableOn fk (ball (center k) (rad k)) :=
      (hfk_cont.continuousOn.integrableOn_compact
        (isCompact_closedBall (center k) (rad k))).mono_set ball_subset_closedBall
    have hmono := setIntegral_mono_on hgrad_int
      (hfk_int.const_mul ((M / ((mSeq k : ℝ) * Real.log 2)) ^ 2))
      isOpen_ball.measurableSet (fun x _ => norm_fderiv_phi_sq_le hM k x)
    rw [integral_const_mul] at hmono
    have hrad_eq : rad k = (2 : ℝ) ^ mSeq k * eps k := by
      unfold eps
      rw [inv_pow]
      have : (2 : ℝ) ^ mSeq k ≠ 0 := by positivity
      field_simp
    have hdyad : ∫ x in ball (center k) (rad k), fk x ≤ (4 * (mSeq k : ℝ) + 1) * V := by
      rw [hrad_eq]
      exact dyadic_integral_bound (center k) (eps_pos k) (mSeq k)
    have h4m1 : (4 * (mSeq k : ℝ) + 1) * V ≤ 5 * (mSeq k : ℝ) * V := by
      have hm1 : (1 : ℝ) ≤ (mSeq k : ℝ) := Nat.one_le_cast.mpr (mSeq_pos k)
      nlinarith
    have hm_pos : (0 : ℝ) < (mSeq k : ℝ) := Nat.cast_pos.mpr (mSeq_pos k)
    have hm_inv : ((mSeq k : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ ^ k := by
      unfold mSeq
      rw [Nat.cast_pow, Nat.cast_ofNat, ← inv_pow]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_right k 2)
    calc
      ∫ x in ball (center k) (rad k), ‖fderiv ℝ (phi k) x‖ ^ 2
          ≤ (M / ((mSeq k : ℝ) * Real.log 2)) ^ 2 * ∫ x in ball (center k) (rad k), fk x := hmono
      _ ≤ (M / ((mSeq k : ℝ) * Real.log 2)) ^ 2 * (5 * (mSeq k : ℝ) * V) :=
        mul_le_mul_of_nonneg_left (hdyad.trans h4m1) (by positivity)
      _ = (5 * (M / Real.log 2) ^ 2 * V) * ((mSeq k : ℝ))⁻¹ := by
        have hm0 : (mSeq k : ℝ) ≠ 0 := hm_pos.ne'
        have hl0 : Real.log 2 ≠ 0 := hlog2.ne'
        field_simp
      _ ≤ (5 * (M / Real.log 2) ^ 2 * V) * (2 : ℝ)⁻¹ ^ k :=
        mul_le_mul_of_nonneg_left hm_inv (by positivity)
  dsimp only [C]
  linarith

private noncomputable def uFun (x : E) : ℝ :=
  ∑' k : ℕ, phi k x

private noncomputable def sSeq (N : ℕ) (x : E) : ℝ :=
  ∑ k ∈ Finset.range N, phi k x

private lemma contDiff_sSeq (N : ℕ) : ContDiff ℝ ∞ (sSeq N) := by
  unfold sSeq
  exact ContDiff.sum (fun k _ => contDiff_phi k)

private lemma hasCompactSupport_sSeq (N : ℕ) : HasCompactSupport (sSeq N) := by
  let K : Set E := ⋃ k ∈ Finset.range N, closedBall (center k) (rad k)
  have hK : IsCompact K :=
    (Finset.range N).isCompact_biUnion (fun k _ => isCompact_closedBall (center k) (rad k))
  refine HasCompactSupport.of_support_subset_isCompact hK ?_
  intro x hx
  by_contra hnot
  apply hx
  show sSeq N x = 0
  unfold sSeq
  apply Finset.sum_eq_zero
  intro k hk
  apply phi_eq_zero_of_not_mem_ball
  intro hb
  exact hnot (Set.mem_biUnion hk (ball_subset_closedBall hb))

private lemma tsupport_sSeq_subset (N : ℕ) : tsupport (sSeq N) ⊆ unitDisk := by
  let K : Set E := ⋃ k ∈ Finset.range N, closedBall (center k) (rad k)
  have hK_closed : IsClosed K :=
    isClosed_biUnion_finset (fun k _ => isClosed_closedBall)
  have hK_sub : K ⊆ unitDisk :=
    Set.iUnion₂_subset (fun k _ => closedBall_subset_unitDisk k)
  refine (closure_minimal ?_ hK_closed).trans hK_sub
  intro x hx
  by_contra hnot
  apply hx
  show sSeq N x = 0
  unfold sSeq
  apply Finset.sum_eq_zero
  intro k hk
  apply phi_eq_zero_of_not_mem_ball
  intro hb
  exact hnot (Set.mem_biUnion hk (ball_subset_closedBall hb))

private lemma fderiv_sSeq (N : ℕ) (x : E) :
    fderiv ℝ (sSeq N) x = ∑ k ∈ Finset.range N, fderiv ℝ (phi k) x := by
  have h : HasFDerivAt (sSeq N) (∑ k ∈ Finset.range N, fderiv ℝ (phi k) x) x := by
    unfold sSeq
    exact HasFDerivAt.fun_sum fun k _ =>
      ((contDiff_phi k).differentiable (by simp) x).hasFDerivAt
  exact h.fderiv

private lemma uFun_eventuallyEq_sSeq {x : E} (hx : x ∈ unitDisk) :
    ∃ K : ℕ, uFun =ᶠ[nhds x] sSeq K := by
  have hx1 : ‖x‖ < 1 := by
    have : x ∈ ball (0 : E) 1 := hx
    rwa [mem_ball, dist_zero_right] at this
  have hpos : 0 < (1 - ‖x‖) / 4 := by linarith
  rcases exists_pow_lt_of_lt_one hpos (by norm_num : (2 : ℝ)⁻¹ < 1) with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  let r : ℝ := (1 + ‖x‖) / 2
  have hxr : x ∈ ball (0 : E) r := by
    rw [mem_ball, dist_zero_right]
    dsimp only [r]
    linarith
  filter_upwards [isOpen_ball.mem_nhds hxr] with y hy
  rw [mem_ball, dist_zero_right] at hy
  show uFun y = sSeq K y
  unfold uFun sSeq
  apply tsum_eq_sum
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  apply phi_eq_zero_of_not_mem_ball
  rw [mem_ball, dist_eq_norm, not_lt]
  have ha_le : aSeq k < (1 - ‖x‖) / 4 := by
    have h1 : aSeq k ≤ aSeq K := aSeq_antitone hk
    have h2 : aSeq K ≤ (2 : ℝ)⁻¹ ^ K := by
      unfold aSeq
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ K)
    linarith
  have htri : ‖center k‖ ≤ ‖y - center k‖ + ‖y‖ := by
    have := norm_add_le (center k - y) y
    rw [sub_add_cancel, norm_sub_rev] at this
    exact this
  rw [norm_center] at htri
  unfold rad
  dsimp only [r] at hy
  linarith [aSeq_pos k]

private lemma contDiffOn_uFun : ContDiffOn ℝ ∞ uFun unitDisk := by
  intro x hx
  rcases uFun_eventuallyEq_sSeq hx with ⟨K, hK⟩
  exact ((contDiff_sSeq K).contDiffAt.congr_of_eventuallyEq hK).contDiffWithinAt

private lemma fderiv_uFun_eq {x : E} (hx : x ∈ unitDisk) :
    fderiv ℝ uFun x = ∑' k : ℕ, fderiv ℝ (phi k) x := by
  rcases uFun_eventuallyEq_sSeq hx with ⟨K, hK⟩
  rw [hK.fderiv_eq, fderiv_sSeq]
  symm
  apply tsum_eq_sum
  intro k hk
  by_contra hne
  have hmem : x ∈ ball (center k) (rad k) := by
    by_contra hnot
    exact hne (fderiv_phi_eq_zero_of_not_mem_ball hnot)
  -- Since `uFun =ᶠ[nhds x] sSeq K`, if `k ≥ K` then `phi k` would contribute at `x` unless `x` is
  -- outside `ball (center k) (rad k)`; re-derive via the ball neighborhood directly.
  have hx1 : ‖x‖ < 1 := by
    have : x ∈ ball (0 : E) 1 := hx
    rwa [mem_ball, dist_zero_right] at this
  have hdisj : ∀ j ∈ Finset.range K, j ≠ k := fun j hj heq => hk (heq ▸ hj)
  have hphi_zero : ∀ j ∈ Finset.range K, phi j =ᶠ[nhds x] (0 : E → ℝ) := fun j hj =>
    phi_eventuallyEq_zero_of_not_mem_ball
      (Set.disjoint_left.mp (balls_disjoint (hdisj j hj)).symm hmem)
  have hsK_zero : sSeq K =ᶠ[nhds x] (0 : E → ℝ) := by
    have hU : ∀ᶠ y in nhds x, ∀ j ∈ Finset.range K, phi j y = 0 :=
      Filter.eventually_all_finset (Finset.range K) |>.mpr hphi_zero
    filter_upwards [hU] with y hy
    show sSeq K y = 0
    exact Finset.sum_eq_zero hy
  have hu_eq_phi : uFun =ᶠ[nhds x] phi k := by
    filter_upwards [isOpen_ball.mem_nhds hmem] with y hy
    show uFun y = phi k y
    unfold uFun
    apply tsum_eq_single k
    intro j hjk
    exact phi_eq_zero_of_not_mem_ball (Set.disjoint_left.mp (balls_disjoint hjk).symm hy)
  have hphi_zero_k : phi k =ᶠ[nhds x] (0 : E → ℝ) :=
    (hu_eq_phi.symm.trans hK).trans hsK_zero
  exact hne (by rw [hphi_zero_k.fderiv_eq]; simp)

private lemma tail_energy_eq (N : ℕ) {x : E} (hx : x ∈ unitDisk) :
    (sSeq N x - uFun x) ^ 2 + ‖fderiv ℝ (sSeq N) x - fderiv ℝ uFun x‖ ^ 2 =
      ∑' k : ℕ, if N ≤ k then energy k x else 0 := by
  by_cases hex : ∃ k0 : ℕ, x ∈ ball (center k0) (rad k0)
  · rcases hex with ⟨k0, hk0⟩
    have hother_phi : ∀ j ≠ k0, phi j x = 0 := fun j hj =>
      phi_eq_zero_of_not_mem_ball (Set.disjoint_left.mp (balls_disjoint hj).symm hk0)
    have hother_fd : ∀ j ≠ k0, fderiv ℝ (phi j) x = 0 := fun j hj =>
      fderiv_phi_eq_zero_of_not_mem_ball (Set.disjoint_left.mp (balls_disjoint hj).symm hk0)
    have hother_en : ∀ j ≠ k0, energy j x = 0 := fun j hj =>
      energy_eq_zero_of_not_mem_ball (Set.disjoint_left.mp (balls_disjoint hj).symm hk0)
    have hu : uFun x = phi k0 x := tsum_eq_single k0 hother_phi
    have hfu : fderiv ℝ uFun x = fderiv ℝ (phi k0) x := by
      rw [fderiv_uFun_eq hx]
      exact tsum_eq_single k0 hother_fd
    have htsum : (∑' k : ℕ, if N ≤ k then energy k x else 0) =
        if N ≤ k0 then energy k0 x else 0 := by
      apply tsum_eq_single k0
      intro j hj
      split_ifs <;> [exact hother_en j hj; rfl]
    rw [htsum, hu, hfu, fderiv_sSeq]
    unfold sSeq
    by_cases hNk : N ≤ k0
    · have hnot : k0 ∉ Finset.range N := by rw [Finset.mem_range]; omega
      have hs0 : ∑ k ∈ Finset.range N, phi k x = 0 :=
        Finset.sum_eq_zero fun k hk => hother_phi k (fun h => hnot (h ▸ hk))
      have hfs0 : ∑ k ∈ Finset.range N, fderiv ℝ (phi k) x = 0 :=
        Finset.sum_eq_zero fun k hk => hother_fd k (fun h => hnot (h ▸ hk))
      rw [if_pos hNk, hs0, hfs0, zero_sub, zero_sub, neg_sq, norm_neg]
      rfl
    · have hmem : k0 ∈ Finset.range N := by rw [Finset.mem_range]; omega
      have hs1 : ∑ k ∈ Finset.range N, phi k x = phi k0 x :=
        Finset.sum_eq_single k0 (fun k _ hk => hother_phi k hk) (fun h => (h hmem).elim)
      have hfs1 : ∑ k ∈ Finset.range N, fderiv ℝ (phi k) x = fderiv ℝ (phi k0) x :=
        Finset.sum_eq_single k0 (fun k _ hk => hother_fd k hk) (fun h => (h hmem).elim)
      rw [if_neg hNk, hs1, hfs1, sub_self, sub_self]
      simp
  · push Not at hex
    have hphi0 : ∀ j, phi j x = 0 := fun j => phi_eq_zero_of_not_mem_ball (hex j)
    have hfd0 : ∀ j, fderiv ℝ (phi j) x = 0 := fun j => fderiv_phi_eq_zero_of_not_mem_ball (hex j)
    have hen0 : ∀ j, energy j x = 0 := fun j => energy_eq_zero_of_not_mem_ball (hex j)
    have hu : uFun x = 0 := by unfold uFun; simp [hphi0]
    have hfu : fderiv ℝ uFun x = 0 := by rw [fderiv_uFun_eq hx]; simp [hfd0]
    have hs : sSeq N x = 0 := by unfold sSeq; simp [hphi0]
    have hfs : fderiv ℝ (sSeq N) x = 0 := by rw [fderiv_sSeq]; simp [hfd0]
    rw [hu, hfu, hs, hfs]
    simp [hen0]

private lemma total_energy_eq {x : E} (hx : x ∈ unitDisk) :
    (uFun x) ^ 2 + ‖fderiv ℝ uFun x‖ ^ 2 = ∑' k : ℕ, energy k x := by
  have h := tail_energy_eq 0 hx
  have hs0 : sSeq 0 x = 0 := by simp [sSeq]
  have hfs0 : fderiv ℝ (sSeq 0) x = 0 := by simp [fderiv_sSeq]
  rw [hs0, hfs0, zero_sub, zero_sub, neg_sq, norm_neg] at h
  simpa only [Nat.zero_le, ↓reduceIte] using h

private lemma integral_tail_energy (N : ℕ) :
    ∫ x in unitDisk, (sSeq N x - uFun x) ^ 2 + ‖fderiv ℝ (sSeq N) x - fderiv ℝ uFun x‖ ^ 2 =
      ∑' k : ℕ, if N ≤ k then ∫ x in unitDisk, energy k x else 0 := by
  let g : ℕ → E → ℝ := fun k x => if N ≤ k then energy k x else 0
  have hcongr : ∫ x in unitDisk,
        ((sSeq N x - uFun x) ^ 2 + ‖fderiv ℝ (sSeq N) x - fderiv ℝ uFun x‖ ^ 2) =
      ∫ x in unitDisk, ∑' k : ℕ, g k x :=
    setIntegral_congr_fun isOpen_ball.measurableSet (fun x hx => tail_energy_eq N hx)
  rw [hcongr]
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (g k) (volume.restrict unitDisk) := by
    intro k
    dsimp only [g]
    split_ifs
    · exact (continuous_energy k).aestronglyMeasurable
    · exact aestronglyMeasurable_const
  have hlint : ∑' k : ℕ, ∫⁻ x in unitDisk, ‖g k x‖ₑ ≠ ⊤ := by
    have hle : ∑' k : ℕ, ∫⁻ x in unitDisk, ‖g k x‖ₑ ≤
        ∑' k : ℕ, ENNReal.ofReal (∫ x in unitDisk, energy k x) := by
      refine ENNReal.tsum_le_tsum fun k => ?_
      dsimp only [g]
      split_ifs
      · have h1 : ∫⁻ x in unitDisk, ‖energy k x‖ₑ =
            ∫⁻ x in unitDisk, ENNReal.ofReal (energy k x) := by
          refine lintegral_congr fun x => Real.enorm_eq_ofReal (energy_nonneg k x)
        rw [h1, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_energy k)
          (ae_of_all _ fun x => energy_nonneg k x)]
      · simp
    have hE_nonneg : ∀ k : ℕ, 0 ≤ ∫ x in unitDisk, energy k x := fun k =>
      setIntegral_nonneg isOpen_ball.measurableSet (fun x _ => energy_nonneg k x)
    rw [← ENNReal.ofReal_tsum_of_nonneg hE_nonneg summable_integral_energy] at hle
    exact ne_of_lt (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
  rw [integral_tsum hmeas hlint]
  congr 1
  funext k
  dsimp only [g]
  split_ifs
  · rfl
  · simp

private lemma memLp_uFun_and_fderiv :
    MemLp uFun 2 (volume.restrict unitDisk) ∧
    MemLp (fderiv ℝ uFun) 2 (volume.restrict unitDisk) := by
  have hu_meas : AEStronglyMeasurable uFun (volume.restrict unitDisk) :=
    contDiffOn_uFun.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet
  have hfu_meas : AEStronglyMeasurable (fderiv ℝ uFun) (volume.restrict unitDisk) :=
    (contDiffOn_uFun.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).aestronglyMeasurable
      isOpen_ball.measurableSet
  have hlint_tot :
      ∫⁻ x in unitDisk, ENNReal.ofReal ((uFun x) ^ 2 + ‖fderiv ℝ uFun x‖ ^ 2) < ⊤ := by
    have h1 : ∫⁻ x in unitDisk, ENNReal.ofReal ((uFun x) ^ 2 + ‖fderiv ℝ uFun x‖ ^ 2) =
        ∫⁻ x in unitDisk, ∑' k : ℕ, ENNReal.ofReal (energy k x) := by
      refine setLIntegral_congr_fun isOpen_ball.measurableSet fun x hx => ?_
      rw [total_energy_eq hx]
      have hsumm : Summable (fun k => energy k x) := by
        by_cases hex : ∃ k0, x ∈ ball (center k0) (rad k0)
        · rcases hex with ⟨k0, hk0⟩
          exact summable_of_ne_finset_zero (s := {k0}) fun k hk =>
            energy_eq_zero_of_not_mem_ball
              (Set.disjoint_left.mp (balls_disjoint (by simpa using hk)).symm hk0)
        · push Not at hex
          have h0 : (fun k => energy k x) = 0 := funext fun k => energy_eq_zero_of_not_mem_ball (hex k)
          rw [h0]
          exact summable_zero
      exact ENNReal.ofReal_tsum_of_nonneg (fun k => energy_nonneg k x) hsumm
    rw [h1, lintegral_tsum (fun k => (continuous_energy k).measurable.ennreal_ofReal.aemeasurable)]
    have hE_nonneg : ∀ k : ℕ, 0 ≤ ∫ x in unitDisk, energy k x := fun k =>
      setIntegral_nonneg isOpen_ball.measurableSet (fun x _ => energy_nonneg k x)
    have h2 : ∑' k : ℕ, ∫⁻ x in unitDisk, ENNReal.ofReal (energy k x) =
        ENNReal.ofReal (∑' k : ℕ, ∫ x in unitDisk, energy k x) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hE_nonneg summable_integral_energy]
      congr 1
      funext k
      exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_energy k)
        (ae_of_all _ fun x => energy_nonneg k x)).symm
    rw [h2]
    exact ENNReal.ofReal_lt_top
  have h1 : Integrable (fun x => (uFun x) ^ 2) (volume.restrict unitDisk) := by
    refine ⟨hu_meas.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) hlint_tot
    linarith [sq_nonneg ‖fderiv ℝ uFun x‖]
  have h2 : Integrable (fun x => ‖fderiv ℝ uFun x‖ ^ 2) (volume.restrict unitDisk) := by
    refine ⟨hfu_meas.norm.pow 2,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) hlint_tot
    linarith [sq_nonneg (uFun x)]
  exact ⟨(memLp_two_iff_integrable_sq hu_meas).mpr h1,
    (memLp_two_iff_integrable_sq_norm hfu_meas).mpr h2⟩

private lemma tendsto_H1 :
    Filter.Tendsto
      (fun N => ∫ x in unitDisk, (sSeq N x - uFun x) ^ 2 + ‖fderiv ℝ (sSeq N) x - fderiv ℝ uFun x‖ ^ 2)
      Filter.atTop (nhds 0) := by
  let E_seq : ℕ → ℝ := fun k => ∫ x in unitDisk, energy k x
  have hsum : Summable E_seq := summable_integral_energy
  have heq : (fun N => ∫ x in unitDisk,
      (sSeq N x - uFun x) ^ 2 + ‖fderiv ℝ (sSeq N) x - fderiv ℝ uFun x‖ ^ 2) =
      fun N => (∑' k : ℕ, E_seq k) - ∑ k ∈ Finset.range N, E_seq k := by
    funext N
    rw [integral_tail_energy N]
    have hsplit : (∑' k : ℕ, if N ≤ k then E_seq k else 0) + ∑ k ∈ Finset.range N, E_seq k =
        ∑' k : ℕ, E_seq k := by
      have htail : (∑' k : ℕ, if N ≤ k then E_seq k else 0) = ∑' k : ℕ, E_seq (k + N) := by
        have hcomp : ∀ k : ℕ, (if N ≤ k then E_seq k else 0) =
            Function.extend (fun j : ℕ => j + N) (fun j : ℕ => E_seq (j + N)) (0 : ℕ → ℝ) k := by
          intro k
          by_cases hk : N ≤ k
          · have : (k - N) + N = k := Nat.sub_add_cancel hk
            rw [if_pos hk, ← this, Function.Injective.extend_apply (add_left_injective N)]
          · rw [if_neg hk, Function.extend_apply']
            · rfl
            · rintro ⟨j, hj⟩
              omega
        simp_rw [hcomp]
        exact tsum_extend_zero (f := fun j : ℕ => E_seq (j + N)) (add_left_injective N)
      rw [htail, add_comm]
      exact hsum.sum_add_tsum_nat_add N
    linarith
  rw [heq]
  have hlim : Filter.Tendsto (fun N => (∑' k : ℕ, E_seq k) - ∑ k ∈ Finset.range N, E_seq k)
      Filter.atTop (nhds ((∑' k : ℕ, E_seq k) - ∑' k : ℕ, E_seq k)) :=
    tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
  simpa only [sub_self] using hlim

private lemma uFun_center (k : ℕ) : uFun (center k) = 1 := by
  unfold uFun
  rw [tsum_eq_single k]
  · exact phi_center k
  · intro j hjk
    exact phi_eq_zero_of_not_mem_ball
      (Set.disjoint_left.mp (balls_disjoint hjk).symm (mem_ball_self (rad_pos k)))

private lemma uFun_midpt (k : ℕ) : uFun (midpt k) = 0 := by
  unfold uFun
  have h0 : ∀ j, phi j (midpt k) = 0 := fun j =>
    phi_eq_zero_of_not_mem_ball (midpt_not_mem_ball k j)
  simp [h0]

private lemma tendsto_aSeq : Filter.Tendsto aSeq Filter.atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  exact h.comp (Filter.tendsto_add_atTop_nat 1)

private lemma tendsto_center : Filter.Tendsto center Filter.atTop (nhds e0) := by
  unfold center
  have h : Filter.Tendsto (fun k => (1 - aSeq k) • e0) Filter.atTop (nhds (((1 : ℝ) - 0) • e0)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_aSeq).smul_const e0
  simpa using h

private lemma tendsto_midpt : Filter.Tendsto midpt Filter.atTop (nhds e0) := by
  unfold midpt
  have h : Filter.Tendsto (fun k => (1 - (2 / 3 : ℝ) * aSeq k) • e0)
      Filter.atTop (nhds (((1 : ℝ) - (2 / 3 : ℝ) * 0) • e0)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 / 3 : ℝ))).mul tendsto_aSeq)).smul_const e0
  simpa using h

private lemma no_continuous_extension :
    ¬ ∃ v : E → ℝ, ContinuousOn v (closure unitDisk) ∧ Set.EqOn v uFun unitDisk := by
  rintro ⟨v, hv_cont, hv_eq⟩
  have he0 : e0 ∈ closure unitDisk :=
    mem_closure_of_tendsto tendsto_center (Filter.Eventually.of_forall center_mem_unitDisk)
  have hvc : Filter.Tendsto (fun k => v (center k)) Filter.atTop (nhds (v e0)) :=
    (hv_cont e0 he0).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_center
        (Filter.Eventually.of_forall fun k => subset_closure (center_mem_unitDisk k)))
  have hvm : Filter.Tendsto (fun k => v (midpt k)) Filter.atTop (nhds (v e0)) :=
    (hv_cont e0 he0).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_midpt
        (Filter.Eventually.of_forall fun k => subset_closure (midpt_mem_unitDisk k)))
  have h1 : (fun k => v (center k)) = fun _ => (1 : ℝ) := funext fun k => by
    rw [hv_eq (center_mem_unitDisk k), uFun_center k]
  have h0 : (fun k => v (midpt k)) = fun _ => (0 : ℝ) := funext fun k => by
    rw [hv_eq (midpt_mem_unitDisk k), uFun_midpt k]
  rw [h1] at hvc
  rw [h0] at hvm
  have h10 : (1 : ℝ) = 0 :=
    (tendsto_nhds_unique tendsto_const_nhds hvc).trans
      (tendsto_nhds_unique hvm tendsto_const_nhds)
  norm_num at h10

end MO475420

theorem OMA.solution : type_of% @OMA.S_mo_475420.main := by
  refine ⟨uFun, contDiffOn_uFun, memLp_uFun_and_fderiv.1, memLp_uFun_and_fderiv.2, ?_,
    no_continuous_extension⟩
  exact ⟨sSeq, fun N => ⟨contDiff_sSeq N, hasCompactSupport_sSeq N, tsupport_sSeq_subset N⟩,
    tendsto_H1⟩
