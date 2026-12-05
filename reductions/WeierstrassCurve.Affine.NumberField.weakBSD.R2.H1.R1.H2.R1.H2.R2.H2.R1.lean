import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @andrewleber

/-! Recover a reflection center and its sign from countably many identities of the
unscaled theta moments. Exponential moments on each half-line make the bilateral
transform entire. Its central vanishing order recovers the sign, and dyadic
rigidity of the nonvanishing factor recovers the translation. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R1

open Filter Topology Set

lemma local_linear (L : ℝ → ℝ) (k δ : ℝ) (_hδ : 0 < δ) (zero : L 0=0)
    (deriv : HasDerivAt L k 0) (double : ∀ x : ℝ, |x|<δ → L (x/2)=L x/2)
    {x : ℝ} (small : |x|<δ) : L x=k*x := by
  by_cases nz : x=0
  · simp [nz,zero]
  let u := fun n : ℕ => x*(1/2:ℝ)^n
  have un (n) : u n ≠ 0 := mul_ne_zero nz (pow_ne_zero _ (by norm_num))
  have us (n) : |u n| < δ := by
    dsimp [u]
    rw [abs_mul,abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n)]
    exact (mul_le_of_le_one_right (abs_nonneg x) (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt small
  have step (n) : u (n+1)=u n/2 := by dsimp [u]; rw [pow_succ]; ring
  have fixed (n) : L (u n)/(u n)=L x/x := by
    induction n with
    | zero => simp [u]
    | succ n ih => rw [step,double _ (us _),← ih]; ring
  have converge : Tendsto u atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall un⟩
    simpa [u] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).const_mul x
  have l := deriv.tendsto_slope_zero.comp converge
  have limit : Tendsto (fun n : ℕ => L x/x) atTop (𝓝 k) := by
    convert l using 1
    ext n
    simp only [Function.comp_apply,zero_add,zero,sub_zero,smul_eq_mul]
    rw [← fixed n,div_eq_inv_mul]
  exact (div_eq_iff nz).mp (tendsto_nhds_unique tendsto_const_nhds limit)

lemma opposite_ratio (H : ℝ → ℝ) (smooth : DifferentiableAt ℝ H 0) (nz : H 0 ≠ 0)
    (dyad : ∀ x : ℝ, (H (2*x)*H (-x)^2)^2=(H (-2*x)*H x^2)^2) :
    ∃ k : ℝ, ∀ᶠ t : ℝ in 𝓝 0, H t=Real.exp (k*t)*H (-t) := by
  let L := fun t => Real.log (H t) - Real.log (H (-t))
  have dL : DifferentiableAt ℝ L 0 := by
    apply (smooth.log nz).sub
    apply DifferentiableAt.log
    · exact (by simpa using smooth : DifferentiableAt ℝ H (-(0:ℝ))).comp 0 differentiableAt_id.neg
    · simpa using nz
  have near : ∀ᶠ x : ℝ in 𝓝 0, 0 < H x/H 0 := by
    have cont := smooth.continuousAt.div_const (H 0)
    exact cont.eventually (lt_mem_nhds (by simp [nz] : (0:ℝ)<H 0/H 0))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp near
  have pos {x : ℝ} (h : |x|<δ) : 0 < H x/H 0 := hball (by simpa [Real.dist_eq] using h)
  have ok {x : ℝ} (h : |x|<δ) : H x ≠ 0 := fun e => by simpa [e] using pos h
  have negsmall {x : ℝ} (h : |x|<δ) : |-x|<δ := by simpa only [abs_neg] using h
  have half {x : ℝ} (h : |x|<δ) : |x/2|<δ := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [abs_nonneg x]
  have dbl (x : ℝ) (h : |x|<δ) : L (x/2)=L x/2 := by
    have e := congrArg Real.log (dyad (x/2))
    have e2 : 2*(x/2)=x := by ring
    have e3 : -2*(x/2)= -x := by ring
    rw [e2,e3,Real.log_pow,Real.log_pow,
        Real.log_mul (ok h) (pow_ne_zero _ (ok (negsmall (half h)))),
        Real.log_mul (ok (negsmall h)) (pow_ne_zero _ (ok (half h))),Real.log_pow,Real.log_pow] at e
    dsimp [L]
    linarith
  refine ⟨deriv L 0,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t ht
  have h : |t|<δ := by simpa [Real.dist_eq] using ht
  have eq := local_linear L (deriv L 0) δ hδ (by simp [L]) dL.hasDerivAt dbl h
  have positive : 0 < H t/H (-t) := by
    have p := div_pos (pos h) (pos (negsmall h))
    rw [div_div_div_cancel_right₀ nz] at p
    exact p
  have logeq : Real.log (H t/H (-t))=deriv L 0*t := (Real.log_div (ok h) (ok (negsmall h))).trans eq
  exact (div_eq_iff (ok (negsmall h))).mp ((Real.exp_log positive).symm.trans (congrArg Real.exp logeq))


open Complex Filter Topology Set

/-- Removing a central zero converts the squared cubic identity into one for the
nonvanishing factor, independent of the order and sign of the central zero. -/
lemma remove_power (M U : ℝ → ℝ) (j : ℕ) (factor : ∀ s, M s=s^j*U s)
    (cubic : ∀ s, (M (2*s)*M (-s)^2)^2=(M (-2*s)*M s^2)^2) (s : ℝ) :
    (U (2*s)*U (-s)^2)^2=(U (-2*s)*U s^2)^2 := by
  by_cases nz : s=0
  · simp [nz]
  have sq (t : ℝ) : (M t)^2=(t^2)^j*(U t)^2 := by
    rw [factor,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm j 2]
  have c := cubic s
  rw [mul_pow,mul_pow] at c
  simp only [sq,neg_mul,neg_sq,mul_pow] at c
  apply mul_left_cancel₀ (show ((2:ℝ)^2)^j*((s^2)^j)^3 ≠ 0 by positivity)
  simp only [neg_mul]
  linear_combination c


lemma entire_ratio (H : ℂ → ℂ) (smooth : Differentiable ℂ H) (nz : H 0 ≠ 0)
    (realH : ∀ t : ℝ, (H t).im=0) (M : ℝ → ℝ) (j : ℕ) (factor : ∀ s, M s=s^j*(H s).re)
    (cubic : ∀ s, (M (2*s)*M (-s)^2)^2=(M (-2*s)*M s^2)^2) :
    ∃ k : ℝ, ∀ z : ℂ, H z=Complex.exp (k*z)*H (-z) := by
  let U := fun t : ℝ => (H (t:ℂ)).re
  have val (t : ℝ) : (U t : ℂ)=H t := by
    apply Complex.ext
    · rfl
    · simpa using (realH t).symm
  have diff : DifferentiableAt ℝ U 0 := by
    have d := (smooth ((0:ℝ):ℂ)).hasDerivAt.real_of_complex.differentiableAt
    exact d
  have nU : U 0 ≠ 0 := by
    intro h
    apply nz
    simpa [h] using (val 0).symm
  obtain ⟨k,localEq⟩ := opposite_ratio U diff nU (remove_power M U j factor cubic)
  refine ⟨k,?_⟩
  let G := fun z : ℂ => Complex.exp (k*z)*H (-z)
  have gs : Differentiable ℂ G := by
    dsimp [G]
    fun_prop
  have eqReal : ∀ᶠ t : ℝ in 𝓝 0, H t=G t := by
    filter_upwards [localEq] with t ht
    have h := congrArg (fun y : ℝ => (y:ℂ)) ht
    simpa only [Complex.ofReal_mul,Complex.ofReal_exp,val,Complex.ofReal_neg,G] using h
  have coeLim : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have freq : ∃ᶠ z : ℂ in 𝓝[≠] 0, H z=G z := by
    by_contra! h
    have hn := coeLim.eventually h
    have he := eqReal.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
    obtain ⟨t,bad,yes⟩ := (hn.and he).exists
    exact bad yes
  have ha : AnalyticOnNhd ℂ H univ := fun z _ => smooth.analyticAt z
  have ga : AnalyticOnNhd ℂ G univ := fun z _ => gs.analyticAt z
  exact congrFun (ha.eq_of_frequently_eq ga freq)

open Filter Topology Set Complex

lemma extract_factor (F : ℂ → ℂ) (df : Differentiable ℂ F) (nf : F ≠ 0)
    (realF : ∀ t : ℝ, (F t).im=0) :
    ∃ (j : ℕ) (H : ℂ → ℂ), Differentiable ℂ H ∧ H 0 ≠ 0 ∧
      (∀ t : ℝ, (H t).im=0) ∧ ∀ z, F z=z^j*H z := by
  have f_an : AnalyticOnNhd ℂ F univ := fun z _ => df.analyticAt z
  have nonlocal : ¬ ∀ᶠ z : ℂ in 𝓝 0, F z=0 := fun h =>
    nf (f_an.eq_of_eventuallyEq analyticOnNhd_const h)
  obtain ⟨j,g,ag,g0,fac⟩ := (df.analyticAt 0).exists_eventuallyEq_pow_smul_nonzero_iff.mpr nonlocal
  simp only [sub_zero,smul_eq_mul] at fac
  let H := fun z : ℂ => if z=0 then g 0 else F z/z^j
  have same : H =ᶠ[𝓝 0] g := by
    filter_upwards [fac] with z hz
    by_cases zz : z=0
    · simp [H,zz]
    · simp [H,zz,hz,mul_div_cancel_left₀ _ (pow_ne_zero j zz)]
  have dh : Differentiable ℂ H := by
    intro z
    by_cases zz : z=0
    · subst z; exact (ag.congr same.symm).differentiableAt
    · have near : H =ᶠ[𝓝 z] (fun t => F t/t^j) := by
        filter_upwards [eventually_ne_nhds zz] with t ht
        simp [H,ht]
      exact ((df z).div (differentiableAt_id.pow _) (pow_ne_zero j zz)).congr_of_eventuallyEq near
  have all (z : ℂ) : F z=z^j*H z := by
    by_cases zz : z=0
    · subst z
      exact (fac.and same).self_of_nhds.1.trans (congrArg (fun a => (0:ℂ)^j*a) same.self_of_nhds.symm)
    · simp only [H,if_neg zz]; field_simp
  have away (t : ℝ) (ht : t ≠ 0) : (H t).im=0 := by
    have cz : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [show H t=F t/(t:ℂ)^j by simp [H,cz],← Complex.ofReal_pow,Complex.div_ofReal_im,realF,zero_div]
  have hz : (H 0).im=0 := by
    have cont : Continuous (fun t : ℝ => (H t).im) := Complex.continuous_im.comp (dh.continuous.comp Complex.continuous_ofReal)
    have tend := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
    have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, (H t).im=0 := by
      filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ))] with t ht
      exact away t ht
    simpa using tendsto_nhds_unique tend (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm he))
  refine ⟨j,H,dh,by simpa [H] using g0,?_,all⟩
  intro t
  by_cases h : t=0
  · simpa [h] using hz
  · exact away t h

lemma dyadic_samples (F : ℂ → ℂ) (df : Differentiable ℂ F)
    (D : ℕ → ℝ) (lim : Tendsto D atTop (𝓝[≠] 0))
    (h : ∀ n, (F (2*(D n:ℂ))*F (-(D n:ℂ))^2)^2=(F (-2*(D n:ℂ))*F (D n)^2)^2) :
    ∀ z : ℂ, (F (2*z)*F (-z)^2)^2=(F (-2*z)*F z^2)^2 := by
  let A := fun z : ℂ => (F (2*z)*F (-z)^2)^2
  let B := fun z : ℂ => (F (-2*z)*F z^2)^2
  have da : Differentiable ℂ A := by dsimp [A]; fun_prop
  have db : Differentiable ℂ B := by dsimp [B]; fun_prop
  have dl : Tendsto (fun n => (D n:ℂ)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (lim.mono_right nhdsWithin_le_nhds),?_⟩
    filter_upwards [lim.eventually self_mem_nhdsWithin] with n hn
    simpa using hn
  have eq : ∃ᶠ z : ℂ in 𝓝[≠] 0, A z=B z := by
    by_contra! ne
    obtain ⟨n,contra⟩ := (dl.eventually ne).exists
    exact contra (h n)
  have aa : AnalyticOnNhd ℂ A univ := fun z _ => da.analyticAt z
  have ba : AnalyticOnNhd ℂ B univ := fun z _ => db.analyticAt z
  exact congrFun (aa.eq_of_frequently_eq ba eq)

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal FourierTransform


lemma weighted_integrable (v : ℝ → ℝ) (cv : Continuous v) (z : ℂ)
    (hi : Integrable (fun t : ℝ => |v t| *Real.exp (z.re*t))) :
    Integrable (fun t : ℝ => (v t : ℂ)*Complex.exp (z*t)) := by
  apply (integrable_norm_iff (by fun_prop)).mp
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using hi

lemma entire_pos (w : ℝ → ℝ) (cw : Continuous w) (pw : ∀ t, 0 ≤ w t)
    (hi : ∀ s : ℝ, Integrable (fun t : ℝ => w t*Real.exp (s*t))) :
    Differentiable ℂ ((fun (w : ℝ → ℝ) (z : ℂ) => ∫ t : ℝ, (w t : ℂ) * Complex.exp (z*t)) w) := by
  let ρ := fun t => ENNReal.ofReal (w t)
  let μ := (volume : Measure ℝ).withDensity ρ
  have hm : Measurable ρ := ENNReal.measurable_ofReal.comp cw.measurable
  have ht : ∀ᵐ t ∂(volume : Measure ℝ), ρ t < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have expSet : integrableExpSet id μ = univ := by
    apply eq_univ_of_forall
    intro s
    change Integrable (fun t : ℝ => Real.exp (s*t)) ((volume : Measure ℝ).withDensity ρ)
    rw [integrable_withDensity_iff_integrable_smul' hm ht]
    simpa [ρ,ENNReal.toReal_ofReal (pw _),smul_eq_mul] using hi s
  have eq : (fun (w : ℝ → ℝ) (z : ℂ) => ∫ t : ℝ, (w t : ℂ) * Complex.exp (z*t)) w = complexMGF id μ := by
    ext z
    unfold complexMGF
    rw [integral_withDensity_eq_integral_toReal_smul hm ht]
    simp [ρ,ENNReal.toReal_ofReal (pw _),Complex.real_smul]
  rw [eq]
  intro z
  exact (hasDerivAt_complexMGF (X := id) (μ := μ) (z := z) (by simp [expSet])).differentiableAt

theorem entire_laplace (v : ℝ → ℝ) (cv : Continuous v)
    (mom : ∀ s : ℝ, Integrable (fun t : ℝ => |v t| *Real.exp (s*t))) :
    Differentiable ℂ ((fun (w : ℝ → ℝ) (z : ℂ) => ∫ t : ℝ, (w t : ℂ) * Complex.exp (z*t)) v) := by
  let P := fun t => max (v t) 0
  let N := fun t => max (-v t) 0
  have cp : Continuous P := cv.max continuous_const
  have cn : Continuous N := cv.neg.max continuous_const
  have pp (t) : 0 ≤ P t := le_max_right _ _
  have pn (t) : 0 ≤ N t := le_max_right _ _
  have part (w : ℝ → ℝ) (cw : Continuous w) (pos : ∀ t, 0 ≤ w t) (le : ∀ t, w t ≤ |v t|) (s : ℝ) :
      Integrable (fun t : ℝ => w t*Real.exp (s*t)) := by
    apply (mom s).mono' (by fun_prop)
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pos t) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (le t) (Real.exp_pos _).le
  have ip := part P cp pp (fun t => max_le (le_abs_self _) (abs_nonneg _))
  have ineg := part N cn pn (fun t => max_le (neg_le_abs _) (abs_nonneg _))
  have decomp : (fun (w : ℝ → ℝ) (z : ℂ) => ∫ t : ℝ, (w t : ℂ) * Complex.exp (z*t)) v = (fun (w : ℝ → ℝ) (z : ℂ) => ∫ t : ℝ, (w t : ℂ) * Complex.exp (z*t)) P-(fun (w : ℝ → ℝ) (z : ℂ) => ∫ t : ℝ, (w t : ℂ) * Complex.exp (z*t)) N := by
    funext z
    have wgt (w : ℝ → ℝ) (cw : Continuous w) (pos : ∀ t, 0 ≤ w t)
        (hi : ∀ s : ℝ, Integrable (fun t : ℝ => w t*Real.exp (s*t))) :=
      weighted_integrable w cw z (by simpa only [abs_of_nonneg (pos _)] using hi z.re)
    change (fun (w : ℝ → ℝ) (z : ℂ) => ∫ t : ℝ, (w t : ℂ) * Complex.exp (z*t)) v z=(fun (w : ℝ → ℝ) (z : ℂ) => ∫ t : ℝ, (w t : ℂ) * Complex.exp (z*t)) P z-(fun (w : ℝ → ℝ) (z : ℂ) => ∫ t : ℝ, (w t : ℂ) * Complex.exp (z*t)) N z
    dsimp only
    rw [← integral_sub (wgt P cp pp ip) (wgt N cn pn ineg)]
    apply integral_congr_ae
    filter_upwards with t
    have e : v t=P t-N t := by dsimp [P,N]; cases le_total (v t) 0 with
        | inl h => simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
        | inr h => simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    rw [← sub_mul,← Complex.ofReal_sub,← e]
  rw [decomp]
  exact (entire_pos P cp pp ip).sub (entire_pos N cn pn ineg)

lemma laplace_real (v : ℝ → ℝ) (s : ℝ) : (fun (w : ℝ → ℝ) (z : ℂ) => ∫ t : ℝ, (w t : ℂ) * Complex.exp (z*t)) v s = ((∫ t : ℝ, v t*Real.exp (s*t) : ℝ) : ℂ) := by
  dsimp only
  rw [← integral_complex_ofReal]
  congr 1
  ext t
  simp

lemma laplace_fourier (v : ℝ → ℝ) (y : ℝ) :
    𝓕 (fun t => (v t:ℂ)) y = (fun (w : ℝ → ℝ) (z : ℂ) => ∫ t : ℝ, (w t : ℂ) * Complex.exp (z*t)) v (-2*Real.pi*y*Complex.I) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  dsimp only
  congr 1
  ext t
  simp only [smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
  rw [mul_comm (v t:ℂ)]
  congr 2
  ring

open MeasureTheory Filter Topology Set Complex
open scoped FourierTransform

lemma cubic_cast (F : ℂ → ℂ) (M : ℝ → ℝ) (realF : ∀ t : ℝ, F t=(M t:ℂ)) (t : ℝ) :
    ((F (2*(t:ℂ))*F (-(t:ℂ))^2)^2=(F (-2*(t:ℂ))*F t^2)^2) ↔
    (M (2*t)*M (-t)^2)^2=(M (-2*t)*M t^2)^2 := by
  have a : F (2*(t:ℂ))=(M (2*t):ℂ) := by simpa using realF (2*t)
  have b : F (-2*(t:ℂ))=(M (-2*t):ℂ) := by simpa using realF (-2*t)
  have c : F (-(t:ℂ))=(M (-t):ℂ) := by simpa using realF (-t)
  rw [a,b,c,realF]
  norm_cast

lemma translate_fourier (f : ℝ → ℂ) (b y : ℝ) :
    𝓕 (fun t => f (t+b)) y = Complex.exp (((2*Real.pi*b*y : ℝ):ℂ)*I)*𝓕 f y := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume : Measure ℝ) (innerₗ ℝ) f b) y
  change 𝓕 (fun t => f (t+b)) y = _ at h
  rw [h]
  simp only [Circle.smul_def,Real.fourierChar_apply,smul_eq_mul]
  change Complex.exp (((2*Real.pi*(y*b):ℝ):ℂ)*I)*_ = _
  ring_nf
  rfl

theorem center_from_samples (v : ℝ → ℝ) (cv : Continuous v)
    (mom : ∀ s : ℝ, Integrable (fun t : ℝ => |v t| * Real.exp (s*t)))
    (cubic : ∀ n : ℕ, let s := (1/2:ℝ)^n
      let M := fun a : ℝ => ∫ t : ℝ, v t*Real.exp (a*t)
      (M (2*s)*M (-s)^2)^2=(M (-2*s)*M s^2)^2) :
    ∃ b : ℝ, ∃ ε : ℂ, (ε=1 ∨ ε= -1) ∧ ∀ t : ℝ, (v (-t+b):ℂ)=ε*(v (t+b):ℂ) := by
  let f := fun t => (v t:ℂ)
  let F := (fun (w : ℝ → ℝ) (z : ℂ) => ∫ t : ℝ, (w t : ℂ) * Complex.exp (z*t)) v
  let M := fun a : ℝ => ∫ t : ℝ, v t*Real.exp (a*t)
  have hi : Integrable f := by
    have z := mom 0
    apply (integrable_norm_iff (by dsimp [f]; fun_prop)).mp
    simpa [f,Real.norm_eq_abs] using z
  have cf : Continuous f := Complex.continuous_ofReal.comp cv
  have fourier (y : ℝ) : 𝓕 f y = F (-2*Real.pi*y*I) := laplace_fourier v y
  by_cases zero : F=0
  · refine ⟨0,1,Or.inl rfl,?_⟩
    have refl := OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1.reflect_of_fourier cf hi (ε := 1) (fun y => by rw [fourier,fourier,zero]; simp)
    simpa [f] using refl
  have df := entire_laplace v cv mom
  have re (s : ℝ) : F s=(M s:ℂ) := laplace_real v s
  obtain ⟨j,H,dh,nH,rH,fact⟩ := extract_factor F df zero (fun t => by rw [re]; simp)
  let D := fun n : ℕ => (1/2:ℝ)^n
  have limit : Tendsto D atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      .of_forall (fun n => pow_ne_zero n (by norm_num))⟩
  have full := dyadic_samples F df D limit (fun n => (cubic_cast F M re _).mpr (cubic n))
  have factR (s : ℝ) : M s = s^j*(H s).re := by
    have ee : (M s : ℂ) = ((s^j : ℝ) : ℂ) * H s := by
      rw [← re, Complex.ofReal_pow, fact (s:ℂ)]
    exact (congrArg Complex.re ee).trans (by simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero])
  obtain ⟨k,phase⟩ := entire_ratio H dh nH rH M j factR (fun s => (cubic_cast F M re s).mp (full s))
  have rel (z : ℂ) : F (-z) = (-1:ℂ)^j * Complex.exp (-(k:ℂ)*z) * F z := by
    rw [fact (-z),fact z,phase (-z),neg_neg,show -z=(-1)*z by ring,mul_pow]
    ring_nf
  let b := k/2
  have freq (y : ℝ) : 𝓕 (fun t => f (t+b)) (-y) = (-1:ℂ)^j * 𝓕 (fun t => f (t+b)) y := by
    rw [translate_fourier,translate_fourier,fourier,fourier]
    simp only [Complex.ofReal_neg]
    rw [show (-2:ℂ)*Real.pi*(-y)*I = -((-2:ℂ)*Real.pi*y*I) by ring,rel]
    have e : (↑(2*Real.pi*b*(-y)) : ℂ)*I + -(k:ℂ)*(-2*Real.pi*y*I) = (↑(2*Real.pi*b*y) : ℂ)*I := by
      dsimp [b]
      push_cast
      ring
    linear_combination (norm := ring_nf) ((-1:ℂ)^j * F (-2*Real.pi*y*I)) *
      ((Complex.exp_add _ _).symm.trans (congrArg Complex.exp e))
  have sign : (-1:ℂ)^j=1 ∨ (-1:ℂ)^j= -1 := by
    rcases Nat.even_or_odd j with even|odd
    · exact Or.inl even.neg_one_pow
    · exact Or.inr odd.neg_one_pow
  exact ⟨b,_,sign,OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1.reflect_of_fourier (cf.comp (continuous_id.add continuous_const)) (hi.comp_add_right b) freq⟩

open MeasureTheory Set

lemma all_weighted_moments (v : ℝ → ℝ) (cv : Continuous v)
    (pos : ∀ n : ℕ, IntegrableOn (fun t : ℝ => |v t| * Real.exp ((n:ℝ)*t)) (Ici 0))
    (neg : ∀ n : ℕ, IntegrableOn (fun t : ℝ => |v t| * Real.exp (-(n:ℝ)*t)) (Iic 0)) :
    ∀ s : ℝ, Integrable (fun t : ℝ => |v t| * Real.exp (s*t)) := by
  intro s
  obtain ⟨n, hn⟩ := exists_nat_ge |s|
  have upper : s ≤ n := (le_abs_self s).trans hn
  have lower : -(n:ℝ) ≤ s := by linarith [neg_le_abs s]
  have right : IntegrableOn (fun t : ℝ => |v t| *Real.exp (s*t)) (Ici 0) := by
    apply (pos n).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right upper ht)) (abs_nonneg _)
  have left : IntegrableOn (fun t : ℝ => |v t| *Real.exp (s*t)) (Iic 0) := by
    apply (neg n).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Iic] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right lower ht)) (abs_nonneg _)
  simpa only [Iic_union_Ici,integrableOn_univ] using left.union right

lemma translated_theta (a : ℕ → ℤ) (W : ℝ → ℝ) (b t : ℝ) :
    (Real.exp t:ℂ) * ∑' n : ℕ, (a n:ℂ)*(W (Real.exp b*n*Real.exp t):ℂ) =
      (Real.exp (-b):ℂ) * ((Real.exp (t+b)*∑' n : ℕ, (a n:ℝ)*W (n*Real.exp (t+b)):ℝ):ℂ) := by
  have series : ((∑' n : ℕ, (a n:ℝ)*W (n*Real.exp (t+b)):ℝ):ℂ) =
      ∑' n : ℕ, (a n:ℂ)*(W (Real.exp b*n*Real.exp t):ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    push_cast
    rw [show (n:ℝ)*Real.exp (t+b) = Real.exp b*n*Real.exp t by rw [Real.exp_add]; ring]
  rw [Complex.ofReal_mul,series,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
  rw [show -b+(t+b)=t by ring]

/-- Continuity and exponentially weighted integrability at large arguments. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun x : ℝ => ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let v := fun t : ℝ => Real.exp t * ∑' n : ℕ, (E.LFunction n : ℝ) * W (n * Real.exp t)
    Continuous v ∧ ∀ n : ℕ, IntegrableOn (fun t : ℝ => |v t| * Real.exp ((n:ℝ)*t)) (Ici 0)

/-- Exponentially weighted integrability of the unscaled theta profile at small arguments. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun x : ℝ => ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let v := fun t : ℝ => Real.exp t * ∑' n : ℕ, (E.LFunction n : ℝ) * W (n * Real.exp t)
    ∀ n : ℕ, IntegrableOn (fun t : ℝ => |v t| * Real.exp (-(n:ℝ)*t)) (Iic 0)

/-- Unsigned identities on a dyadic sequence for the real bilateral moments. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun x : ℝ => ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let v := fun t : ℝ => Real.exp t * ∑' n : ℕ, (E.LFunction n : ℝ) * W (n * Real.exp t)
    let M := fun s : ℝ => ∫ t : ℝ, v t * Real.exp (s*t)
    ∀ n : ℕ, let s := (1/2:ℝ)^n
      (M (2*s)*M (-s)^2)^2 = (M (-2*s)*M s^2)^2

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2.H2 := by
  intro large small samples K _ _ _ E _ degree d W g
  let v := fun t : ℝ => Real.exp t * ∑' n : ℕ, (E.LFunction n : ℝ)*W (n*Real.exp t)
  obtain ⟨cv,right⟩ := large K E degree
  obtain ⟨b,ε,sign,refl⟩ := center_from_samples v cv
    (all_weighted_moments v cv right (small K E degree)) (samples K E degree)
  refine ⟨Real.exp b,Real.exp_pos _,ε,sign,?_⟩
  intro t
  have shift (s : ℝ) : g (Real.exp b) s = (Real.exp (-b):ℂ) * (v (s+b):ℂ) :=
    translated_theta (fun n => E.LFunction n) W b s
  rw [shift,shift,refl]
  ring

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R1
