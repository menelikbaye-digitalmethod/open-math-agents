import OMAStatements.S_mo_89013

namespace RankOneVolumes
open OMA.S_mo_89013 MeasureTheory Metric Filter Topology
open scoped Pointwise

private theorem trace_killing (m p q:ℕ) {L:Type} [LieRing L] [LieAlgebra ℝ L]
    (H:L) (e:Module.Basis (Roots m p q) ℝ L)
    (roots:∀ i, LieAlgebra.ad ℝ L H (e i)=weight i • e i) :
    killingForm ℝ L H H=2*(p:ℝ)+8*(q:ℝ) := by
  classical
  rw [killingForm_apply_apply,LinearMap.trace_eq_matrix_trace ℝ e]
  have entry (i:Roots m p q) : LinearMap.toMatrix e e (LieAlgebra.ad ℝ L H ∘ₗ LieAlgebra.ad ℝ L H) i i=weight i*weight i := by
    simp [LinearMap.toMatrix_apply,roots]
  simp only [Matrix.trace,Matrix.diag_apply,entry]
  simp [Roots,Fintype.sum_sum_type,weight] <;> ring

private noncomputable def sh := dslope Real.sinh 0
private theorem sh_cont : Continuous sh := by
  rw [← continuousOn_univ]
  apply (continuousOn_dslope (Filter.univ_mem : Set.univ∈𝓝 (0:ℝ))).mpr
  exact ⟨Real.continuous_sinh.continuousOn,Real.differentiable_sinh.differentiableAt⟩
private theorem sh_eq (t:ℝ) : t*sh t=Real.sinh t := by
  simpa [sh,smul_eq_mul] using sub_smul_dslope Real.sinh (0:ℝ) t
private theorem sh_zero : sh 0=1 := by simp [sh,Real.deriv_sinh]

private noncomputable def factor (p q:ℕ) (u:ℝ) := (2*sh u)^p*(4*sh (2*u))^q
private theorem fcont (p q:ℕ) : Continuous (factor p q) := by
  unfold factor
  exact ((continuous_const.mul sh_cont).pow _).mul ((continuous_const.mul (sh_cont.comp (continuous_const.mul continuous_id))).pow _)
private theorem fzero (p q:ℕ) : factor p q 0=2^(p+2*q) := by
  simp [factor,sh_zero,pow_add,pow_mul]
  norm_num
private theorem gam (p q:ℕ) (u:ℝ) : gamma p q u=u^(p+q)*factor p q u := by
  have one (x:ℝ) : Real.exp x-Real.exp (-x)=2*(x*sh x) := by rw [sh_eq,Real.sinh_eq]; ring
  dsimp [gamma,factor]
  rw [one,one,pow_add]
  have e1 : 2*(u*sh u)=u*(2*sh u) := by ring
  have e2 : 2*(2*u*sh (2*u))=u*(4*sh (2*u)) := by ring
  rw [e1,e2,mul_pow,mul_pow]; ring

private noncomputable def radial (p q:ℕ) (t:ℝ) := ∫ x in (0:ℝ)..1,x^(p+q)*factor p q (t*x)
private theorem rcont (p q:ℕ) : Continuous (radial p q) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (continuous_snd.pow _).mul ((fcont p q).comp (continuous_fst.mul continuous_snd))
private theorem rzero (p q:ℕ) : radial p q 0=2^(p+2*q)/(p+q+1:ℝ) := by
  unfold radial
  simp only [zero_mul,fzero,intervalIntegral.integral_mul_const,integral_pow]
  push_cast; simp; ring
private theorem polar (p q:ℕ) (t:ℝ) :
    (∫ x in (0:ℝ)..t,gamma p q x)=t^(p+q+1)*radial p q t := by
  have scale := intervalIntegral.mul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) (f:=gamma p q) t
  simp only [mul_zero,mul_one] at scale
  rw [← scale]
  have h (x:ℝ) : gamma p q (t*x)=t^(p+q)*(x^(p+q)*factor p q (t*x)) := by rw [gam,mul_pow]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,pow_succ]; unfold radial; ring

private noncomputable def normalScaled {p q:ℕ} (J:Tangent p q→ℝ) (r:ℝ) :=
  ∫ v in closedBall (0:Tangent p q) 1,J (r • v)
private theorem ncont {p q:ℕ} (J:Tangent p q→ℝ) (h:Continuous J) : Continuous (normalScaled J) := by
  apply continuous_parametric_integral_of_continuous (μ:=volume) _ (isCompact_closedBall _ _)
  exact h.comp (continuous_fst.smul continuous_snd)
private theorem nzero {p q:ℕ} (J:Tangent p q→ℝ) (h:J 0=1) : normalScaled J 0=unitVol p q := by
  simp [normalScaled,unitVol,h]
private theorem normal_scale {p q:ℕ} (J:Tangent p q→ℝ) {r:ℝ} (hr:0<r) :
    (∫ v in closedBall 0 r,J v)=r^(p+q+1)*normalScaled J r := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Tangent p q)) J (closedBall 0 1) hr
  rw [smul_unitClosedBall_of_nonneg hr.le] at h
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at h
  change normalScaled J r=_ at h
  rw [h]; field_simp

end RankOneVolumes

open OMA.S_mo_89013 RankOneVolumes MeasureTheory Metric Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_89013.main := by
  intro m p q hr L _ _ H e roots X _ _ o dx dg c hc inv J hJ origin normal cartan
  have kill := trace_killing m p q H e roots
  refine ⟨kill,?_⟩
  let h := Real.sqrt (2*(p:ℝ)+8*(q:ℝ))
  have rr : 0<(p:ℝ)+q := by exact_mod_cast hr
  have hp : 0<h := Real.sqrt_pos.mpr (by nlinarith [Nat.cast_nonneg p (α:=ℝ),Nat.cast_nonneg q (α:=ℝ)])
  have hsmall : Tendsto (fun t:ℝ => h*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hcont : Continuous (fun t:ℝ => h*t) := by fun_prop
      have lim : Tendsto (fun t:ℝ => h*t) (𝓝[>] 0) (𝓝 (h*(0:ℝ))) :=
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      rwa [mul_zero] at lim
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hp ht
  have eq : ∀ᶠ t:ℝ in 𝓝[>] 0, h^(p+q+1)*normalScaled J (h*t)=c*radial p q t := by
    filter_upwards [hsmall.eventually normal,self_mem_nhdsWithin] with t hN ht
    have Ht : 0<t := ht
    have cp := cartan t Ht
    rw [kill,polar] at cp
    change dg.real (closedBall o (h*t))=_ at cp
    rw [normal_scale J (mul_pos hp Ht)] at hN
    rw [inv,measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at hN
    change c*dg.real (closedBall o (h*t))=(h*t)^(p+q+1)*normalScaled J (h*t) at hN
    rw [cp,mul_pow] at hN
    apply (mul_left_cancel₀ (pow_ne_zero (p+q+1) Ht.ne'))
    linarith
  have left : Continuous (fun t:ℝ => h^(p+q+1)*normalScaled J (h*t)) :=
    continuous_const.mul ((ncont J hJ).comp (continuous_const.mul continuous_id))
  have right : Continuous (fun t:ℝ => c*radial p q t) := continuous_const.mul (rcont _ _)
  have he := tendsto_nhds_unique_of_eventuallyEq ((left.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((right.tendsto 0).mono_left nhdsWithin_le_nhds) eq
  simp only [mul_zero,nzero J origin,rzero] at he
  change c=(p+q+1:ℝ)*unitVol p q*h^(p+q+1)/2^(p+2*q)
  apply (eq_div_iff (by positivity)).mpr
  field_simp at he
  linarith
