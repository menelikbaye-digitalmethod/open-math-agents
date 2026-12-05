import OMAStatements.S_mo_92969

open Complex Set Metric Filter Topology MeasureTheory ProbabilityTheory OMA.S_mo_92969

-- A zero-free entire function has an entire logarithm: integrate its logarithmic derivative.
private theorem entireLog {g : ℂ → ℂ} (dg : Differentiable ℂ g) (hg : ∀ z, g z ≠ 0) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, exp (H z) = g z := by
  have dlog : Differentiable ℂ (fun z => deriv g z / g z) := dg.deriv.div dg hg
  obtain ⟨H,h0,hH⟩ := dlog.isExactOn_univ.with_val_at 0 (log (g 0))
  have hd z := hH z (mem_univ z)
  have dH : Differentiable ℂ H := fun z => (hd z).differentiableAt
  let q := fun z => g z / exp (H z)
  have hq (z : ℂ) : HasDerivAt q 0 z := by
    apply ((dg z).hasDerivAt.fun_div (hd z).cexp (exp_ne_zero _)).congr_deriv
    field_simp [hg z]
    ring
  refine ⟨H,dH,fun z => ?_⟩
  have hc := is_const_of_deriv_eq_zero (fun u => (hq u).differentiableAt) (fun u => (hq u).deriv) z 0
  change g z / exp (H z) = g 0 / exp (H 0) at hc
  rw [h0,exp_log (hg 0),div_self (hg 0),div_eq_one_iff_eq (exp_ne_zero _)] at hc
  exact hc.symm

-- Borel-Carathéodory bounds the difference quotient on the whole plane.
private theorem affine_of_re_le (H : ℂ → ℂ) (dH : Differentiable ℂ H) (C : ℝ)
    (hC : 0 ≤ C) (hb : ∀ z, (H z).re ≤ C+‖z‖) :
    ∃ b : ℂ, ∀ z, H z = z*b+H 0 := by
  have lip (z : ℂ) : ‖H z-H 0‖ ≤ 8*‖z‖ := by
    let R := 2*(‖z‖+C+‖H 0‖+1)
    have hR : 0 < R := by dsimp [R]; positivity
    have hzR : ‖z‖ < R := by dsimp [R]; linarith [norm_nonneg z,norm_nonneg (H 0)]
    have hM : 0 < C+R+‖H 0‖ := by positivity
    have hh := Complex.borelCaratheodory_zero (f := fun w => H w-H 0) hM
      (dH.sub_const _).differentiableOn (by
        intro w hw
        change (H w).re - (H 0).re ≤ C+R+‖H 0‖
        linarith [hb w,mem_ball_zero_iff.mp hw,abs_re_le_norm (H 0),neg_le_abs (H 0).re])
      hR (mem_ball_zero_iff.mpr hzR) (by simp)
    refine hh.trans ((div_le_iff₀ (sub_pos.mpr hzR)).mpr ?_)
    have ha : 2*(C+R+‖H 0‖) ≤ 8*(R-‖z‖) := by dsimp [R]; linarith [norm_nonneg z,norm_nonneg (H 0)]
    nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg z)]
  have ds : Differentiable ℂ (dslope H 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr dH.differentiableOn)
  have bound : Bornology.IsBounded (range (dslope H 0)) := by
    apply isBounded_iff_subset_closedBall (0:ℂ) |>.mpr
    refine ⟨max 8 ‖dslope H 0 0‖,?_⟩
    rintro _ ⟨z,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    by_cases hz : z = 0
    · simp [hz]
    · apply le_trans _ (le_max_left _ _)
      have h := congrArg norm (sub_smul_dslope H 0 z)
      rw [sub_zero,norm_smul] at h
      exact (le_of_mul_le_mul_left (by nlinarith [lip z] : ‖z‖*‖dslope H 0 z‖ ≤ ‖z‖*8)
        (norm_pos_iff.mpr hz))
  refine ⟨dslope H 0 0,fun z => ?_⟩
  have h := sub_smul_dslope H 0 z
  rw [sub_zero,smul_eq_mul,ds.apply_eq_apply_of_bounded bound z 0] at h
  linear_combination -h

-- Remove the zero of finite order at the origin while preserving entire differentiability.
private theorem removeZero (F : ℂ → ℂ) (dF : Differentiable ℂ F) (h0 : F 0 = 0)
    (hn : ∀ z, z ≠ 0 → F z ≠ 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), 0 < m ∧ Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧
      ∀ z, F z = z^m * g z := by
  classical
  have hnot : ¬ ∀ᶠ z in 𝓝 (0:ℂ), F z = 0 := by
    intro h
    have hnz : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 := self_mem_nhdsWithin
    obtain ⟨z,hz,he⟩ := (hnz.and (h.filter_mono nhdsWithin_le_nhds)).exists
    exact hn z hz he
  obtain ⟨m,k,dk,hk,heq⟩ := ((dF.analyticAt 0).exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnot
  have heq' : ∀ᶠ z in 𝓝 (0:ℂ), F z = z^m*k z := by simpa only [sub_zero,smul_eq_mul] using heq
  have hm : m ≠ 0 := by intro h; have := heq'.self_of_nhds; simp [h,h0] at this; exact hk this.symm
  let g := fun z => if z = 0 then k 0 else F z / z^m
  have hg0 : g =ᶠ[𝓝 0] k := by
    filter_upwards [heq'] with z hz
    by_cases h : z = 0
    · simp [g,h]
    · simp [g,h,hz,pow_ne_zero m h]
  refine ⟨m,g,Nat.pos_of_ne_zero hm,?_,?_,?_⟩
  · intro z
    by_cases hz : z = 0
    · subst z; exact dk.differentiableAt.congr_of_eventuallyEq hg0
    · apply ((dF z).div ((differentiableAt_id).pow _) (pow_ne_zero _ hz)).congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw using if_neg hw
  · intro z
    by_cases hz : z = 0
    · simpa [g,hz] using hk
    · simpa [g,hz] using div_ne_zero (hn z hz) (pow_ne_zero m hz)
  · intro z
    by_cases hz : z = 0
    · simp [hz,h0,hm]
    · simp only [g,if_neg hz]
      field_simp [hz]

private theorem multiplier {M : ℂ → ℂ} (dM : Differentiable ℂ M) (h0 : M 0 = 1)
    (growth : ∀ z, ‖M z‖ ≤ Real.exp ‖z‖) (him : ∀ t : ℝ, ‖M (t*I)‖ ≤ 1) :
    ∃ z : ℂ, z ≠ 0 ∧ M z = 1 := by
  by_contra! hn
  let F := fun z => M z-1
  obtain ⟨m,g,hm,dg,gn,hf⟩ := removeZero F (dM.sub_const 1)
    (by simp [F,h0]) (fun z hz => sub_ne_zero.mpr (hn z hz))
  obtain ⟨H,dH,hg⟩ := entireLog dg gn
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn dH.continuous.continuousOn
  have reBound z : (H z).re ≤ max C 1 + ‖z‖ := by
    by_cases hz : ‖z‖ ≤ 1
    · have hh := hC z (mem_closedBall_zero_iff.mpr hz)
      linarith [re_le_norm (H z),le_max_left C 1,norm_nonneg z]
    · have hz' : 1 ≤ ‖z‖^m := one_le_pow₀ (le_of_not_ge hz)
      have hb : ‖g z‖ ≤ ‖F z‖ := by
        rw [hf,norm_mul,norm_pow]
        exact le_mul_of_one_le_left (norm_nonneg _) hz'
      have h1 : ‖F z‖ ≤ Real.exp ‖z‖ + 1 :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith [growth z])
      have hh : Real.exp (H z).re ≤ Real.exp (1+‖z‖) := by
        rw [← norm_exp,hg,Real.exp_add]
        have he : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg _)
        nlinarith [Real.add_one_le_exp (1:ℝ),mul_le_mul_of_nonneg_right
          (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos ‖z‖).le]
      linarith [Real.exp_le_exp.mp hh,le_max_right C 1]
  obtain ⟨b,hb⟩ := affine_of_re_le H dH _ (le_max_of_le_right zero_le_one) reBound
  let t : ℝ := 1+3/‖g 0‖
  have hgpos := norm_pos_iff.mpr (gn 0)
  have ht : 1 ≤ t := by dsimp [t]; linarith [div_pos (by norm_num : (0:ℝ) < 3) hgpos]
  have hbig : 2 < t * ‖g 0‖ := by dsimp [t]; field_simp; nlinarith
  have ray (u : ℝ) (hu : |u| = t) (hpos : 0 ≤ ((u:ℂ)*I*b).re) : False := by
    let z : ℂ := (u:ℂ)*I
    have hnorm : ‖z‖ = t := by simp [z,Real.norm_eq_abs,hu]
    have hlow : ‖g 0‖ ≤ ‖g z‖ := by
      rw [← hg,← hg,norm_exp,norm_exp,Real.exp_le_exp,hb z,add_re]
      linarith
    have htop : ‖F z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [him u])
    rw [hf,norm_mul,norm_pow,hnorm] at htop
    have hp : t ≤ t^m := by simpa using pow_le_pow_right₀ ht (show 1 ≤ m by omega)
    linarith [mul_le_mul hp hlow hgpos.le (pow_nonneg (by linarith : 0 ≤ t) m)]
  by_cases hp : 0 ≤ ((t:ℂ)*I*b).re
  · exact ray t (abs_of_nonneg (by linarith)) hp
  · exact ray (-t) (by rw [abs_neg,abs_of_nonneg (by linarith)]) (by simpa using (le_of_not_ge hp))

private noncomputable def profile (w : ℂ) (t : ℝ) := (exp (w*t) / w^2).re

private theorem profile_smooth (w : ℂ) : ContDiff ℝ 2 (profile w) :=
  (show ContDiff ℂ 2 (fun z : ℂ => exp (w*z) / w^2) by fun_prop).real_of_complex

private theorem profile_second (w : ℂ) (hw : w ≠ 0) : deriv (deriv (profile w)) 0 = 1 := by
  have h (t : ℝ) := ((((hasDerivAt_id (t:ℂ)).const_mul w).cexp).div_const (w^2)).real_of_complex
  have h' : deriv (profile w) = (fun t : ℝ => (exp (w*t) * w / w^2).re) := by
    funext t
    unfold profile
    simpa using (h t).deriv
  rw [h']
  have h'' := ((((((hasDerivAt_id (0:ℂ)).const_mul w).cexp).mul_const w).div_const (w^2)))
  have hh := (h''.real_of_complex (z := (0:ℝ))).deriv
  simpa [id_eq,pow_two,hw] using hh

theorem OMA.solution : type_of% @OMA.S_mo_92969.main := by
  classical
  intro n hn
  let i : Fin n := ⟨0,hn⟩
  let : Nonempty (Fin n) := ⟨i⟩
  let S := sphere (0 : Space n) 1
  let σ := (volume : Measure (Space n)).toSphere
  let μ : Measure S := (σ univ)⁻¹ • σ
  let : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let X : S → ℝ := fun u => (u : Space n) i
  have hX : Continuous X := (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  have BX (u : S) : |X u| ≤ 1 := by
    have hu : ‖(u : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    simpa only [X,← Real.norm_eq_abs,hu] using PiLp.norm_apply_le (p := 2) (u : Space n) i
  have intExp (t : ℝ) : Integrable (fun u => Real.exp (t*X u)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul hX)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hset : integrableExpSet X μ = univ := eq_univ_of_forall intExp
  let M := complexMGF X μ
  have dM : Differentiable ℂ M := fun z =>
    (hasDerivAt_complexMGF (X := X) (μ := μ) (z := z) (by simp [hset])).differentiableAt
  have h0 : M 0 = 1 := by simp [M,complexMGF]
  have bound (z : ℂ) : ‖M z‖ ≤ Real.exp ‖z‖ := by
    apply norm_complexMGF_le_mgf.trans
    calc
      mgf X μ z.re ≤ ∫ _ : S, Real.exp ‖z‖ ∂μ := by
        apply integral_mono (intExp _) (integrable_const _)
        intro u
        apply Real.exp_le_exp.mpr
        calc
          z.re * X u ≤ |z.re * X u| := le_abs_self _
          _ = |z.re| * |X u| := abs_mul _ _
          _ ≤ ‖z‖ * 1 := mul_le_mul (abs_re_le_norm z) (BX u) (abs_nonneg _) (norm_nonneg _)
          _ = ‖z‖ := mul_one _
      _ = _ := by simp
  have imag (t : ℝ) : ‖M (t*I)‖ ≤ 1 := by
    apply norm_complexMGF_le_mgf.trans
    simp [mgf]
  obtain ⟨w,hw,hM⟩ := multiplier dM h0 bound imag
  let f := fun x : Space n => profile w (x i)
  refine ⟨f,(profile_smooth w).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff,⟨0,?_⟩,1,by norm_num,?_⟩
  · rw [Finset.sum_eq_single i]
    · simpa [f,EuclideanSpace.single_apply,PiLp.smul_apply] using
        ((profile_second w hw).trans_ne one_ne_zero)
    · intro j _ hj
      simp [f,PiLp.smul_apply,EuclideanSpace.single_apply,hj,Ne.symm hj]
    · simp
  · intro c
    let a := exp (w*(c i)) / w^2
    change (∫ u : S, f (c + (1:ℝ) • (u : Space n)) ∂μ) = f c
    have heq (u : S) : f (c + (1:ℝ) • (u : Space n)) = (a * exp (w*X u)).re := by
      simp only [one_smul,f,profile,PiLp.add_apply,Complex.ofReal_add,mul_add,exp_add,a,X]
      congr 1
      ring
    simp_rw [heq]
    have hc : Continuous (fun u : S => a * exp (w * X u)) := by fun_prop
    have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    calc
      _ = (∫ u : S, a * exp (w*X u) ∂μ).re := integral_re hi
      _ = (a * M w).re := by rw [integral_const_mul]; rfl
      _ = f c := by rw [hM,mul_one]; rfl
