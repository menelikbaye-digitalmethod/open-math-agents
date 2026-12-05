import OMAStatements.S_mo_446903

open OMA.S_mo_446903 MeasureTheory ProbabilityTheory Set
namespace GaussianCylinder

private noncomputable abbrev μ : Measure T := AddCircle.haarAddCircle
private noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1
private noncomputable def line : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight oneJet

private theorem law_eq : gauss = γ.map line := rfl
private theorem line_apply (x:ℝ) : line x=x • oneJet := rfl

private theorem centered (L:V →L[ℝ] ℝ) : ∫ v,L v ∂gauss=0 := by
  rw [law_eq,integral_map line.continuous.measurable.aemeasurable L.continuous.aestronglyMeasurable]
  simp only [line_apply,map_smul,smul_eq_mul,integral_mul_const,γ,integral_id_gaussianReal,zero_mul]

private noncomputable def avgC : C(T,ℝ) →L[ℝ] ℝ :=
  (MeasureTheory.L1.integralCLM (μ:=μ)).comp (ContinuousMap.toLp 1 μ ℝ)

private noncomputable def proj : V →L[ℝ] C(T,ℝ) :=
  (ContinuousLinearMap.proj 0).comp smoothJets.subtypeL

private noncomputable def avg : V →L[ℝ] ℝ := avgC.comp proj
private theorem avg_eq (v:V) : avg v=mean v := by
  change MeasureTheory.L1.integralCLM (ContinuousMap.toLp 1 μ ℝ (v.val 0))=_
  rw [← L1.integral_eq,L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp μ _)
private theorem avg_one : avg oneJet=1 := by rw [avg_eq]; simp [mean,oneJet]
private theorem size_one : sizeSq oneJet=1 := by simp [sizeSq,oneJet]
private theorem avg_line (x:ℝ) : avg (line x)=x := by rw [line_apply,map_smul,avg_one,smul_eq_mul,mul_one]

private theorem mean_le (w:V) : (avg w)^2 ≤ sizeSq w := by
  have lp : MemLp (fun x:T => w.val 0 x) 2 μ := ContinuousMap.memLp μ ℝ (w.val 0)
  have ge := variance_nonneg (fun x:T => w.val 0 x) μ
  rw [variance_eq_sub lp] at ge
  rw [avg_eq]
  change (∫ x:T,w.val 0 x ∂μ)^2 ≤ ∫ x:T,(w.val 0 x)^2 ∂μ
  exact sub_nonneg.mp ge

private theorem dual (a:ℝ) : dualSize (a • avg) = |a| := by
  let S := Set.range fun w : {w:V // sizeSq w ≤ 1} => |(a • avg) w.val|
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨⟨oneJet,size_one.le⟩,by simp [avg_one]⟩
  · rintro _ ⟨⟨w,hw⟩,rfl⟩
    change |a*avg w|≤|a|
    rw [abs_mul]
    have h : |avg w| ≤ 1 := by
      have m := (mean_le w).trans hw
      nlinarith [sq_abs (avg w)]
    simpa using mul_le_mul_of_nonneg_left h (abs_nonneg a)

private theorem exp_mean (t:ℝ) : ∫ x:ℝ,Real.exp (t*x) ∂γ=Real.exp (t^2/2) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ:=0) (v:=1)) t
  simpa only [mgf,zero_mul,NNReal.coe_one,one_mul,zero_add] using h

private theorem law_integral (g:ℝ→ℝ) (hg:Continuous g) :
    ∫ v:V,g (avg v) ∂gauss=∫ x:ℝ,g x ∂γ := by
  change (∫ v,(g ∘ avg) v ∂gauss)=_
  rw [law_eq,integral_map line.continuous.measurable.aemeasurable (hg.comp avg.continuous).aestronglyMeasurable]
  change (∫ x,g (avg (line x)) ∂γ)=_
  simp only [avg_line]
private theorem law_ig (g:ℝ→ℝ) (hg:Continuous g) (ig:Integrable g γ) :
    Integrable (fun v => g (avg v)) gauss := by
  change Integrable (g ∘ avg) gauss
  rw [law_eq,integrable_map_measure (hg.comp avg.continuous).aestronglyMeasurable line.continuous.measurable.aemeasurable]
  change Integrable (fun x => g (avg (line x))) γ
  simpa only [avg_line] using ig

private noncomputable def curve (t x:ℝ) := Real.exp (t*x)-Real.exp (t^2/2)
private noncomputable def scalarSlope (t x:ℝ) := t*Real.exp (t*x)
private theorem curve_deriv (t x:ℝ) : HasDerivAt (curve t) (scalarSlope t x) x := by
  unfold curve scalarSlope
  simpa [mul_comm] using (((hasDerivAt_id x).const_mul t).exp.sub_const (Real.exp (t^2/2)))
private theorem ig_curve (t:ℝ) : Integrable (curve t) γ :=
  (integrable_exp_mul_gaussianReal t).sub (integrable_const _)
private theorem ig_curve_sq (t:ℝ) : Integrable (fun x => (curve t x)^2) γ := by
  have ig := ((integrable_exp_mul_gaussianReal (μ:=0) (v:=1) (2*t)).sub
    ((integrable_exp_mul_gaussianReal t).const_mul (2*Real.exp (t^2/2)))).add (integrable_const (Real.exp (t^2/2)^2))
  refine ig.congr (ae_of_all _ (fun x => ?_))
  change Real.exp (2*t*x)-_+_=_
  rw [show 2*t*x=t*x+t*x by ring,Real.exp_add]
  unfold curve; ring

private theorem mean_curve (t:ℝ) : ∫ x,curve t x ∂γ=0 := by
  rw [show (curve t) = (fun x => Real.exp (t*x) - Real.exp (t^2/2)) from rfl,integral_sub (integrable_exp_mul_gaussianReal _) (integrable_const _)]
  simp [exp_mean]

private theorem var_curve (t:ℝ) : ∫ x,(curve t x)^2 ∂γ =
    Real.exp (t^2/2)^2 * (Real.exp (t^2)-1) := by
  have E (x:ℝ) : (curve t x)^2=Real.exp ((2*t)*x)-2*Real.exp (t^2/2)*Real.exp (t*x)+Real.exp (t^2/2)^2 := by
    rw [show (2*t)*x=t*x+t*x by ring,Real.exp_add]; unfold curve; ring
  simp_rw [E]
  have ig : Integrable (fun x => Real.exp ((2*t)*x)-2*Real.exp (t^2/2)*Real.exp (t*x)) γ :=
    (integrable_exp_mul_gaussianReal _).sub ((integrable_exp_mul_gaussianReal _).const_mul _)
  rw [integral_add ig (integrable_const _),
    integral_sub (integrable_exp_mul_gaussianReal _) ((integrable_exp_mul_gaussianReal _).const_mul _),
    integral_const_mul,exp_mean,exp_mean,integral_const]
  have A : Real.exp (t^2) = Real.exp (t^2/2)^2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have B : Real.exp ((2*t)^2/2)=Real.exp (t^2)^2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp only [probReal_univ,one_smul,B,A]
  ring

private theorem large (K:ℝ) (hk:0≤K) :
    ∃ t:ℝ,0 < t ∧ K*(t*Real.exp (t^2/2)) <
      Real.sqrt (Real.exp (t^2/2)^2*(Real.exp (t^2)-1)) := by
  let t := 2*(K+1)
  have ht : 0 < t := by dsimp [t]; linarith
  refine ⟨t,ht,?_⟩
  have E := Real.add_one_le_exp (t^2/2)
  have p := Real.exp_pos (t^2/2)
  have e : Real.exp (t^2/2)^2=Real.exp (t^2) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have E' := pow_le_pow_left₀ (by positivity : 0 ≤ t^2/2+1) E 2
  rw [e] at E'
  have klt : K^2 < t^2/4 := by dsimp [t]; nlinarith
  have H := mul_lt_mul_of_pos_right klt (sq_pos_of_pos ht)
  have gap : (K*t)^2 < Real.exp (t^2)-1 := by nlinarith [sq_nonneg t]
  apply Real.lt_sqrt_of_sq_lt
  nlinarith [mul_lt_mul_of_pos_left gap (sq_pos_of_pos p)]

end GaussianCylinder

open GaussianCylinder in
theorem OMA.solution : type_of% @OMA.S_mo_446903.main := by
  refine ⟨?_,centered,avg,avg_eq,?_⟩
  · rw [law_eq]; exact isGaussian_map_of_measurable line.continuous.measurable
  intro K hK
  obtain ⟨t,ht,big⟩ := large K hK
  let D (v:V) : V →L[ℝ] ℝ := scalarSlope t (avg v) • avg
  have cont : Continuous (curve t) := by unfold curve; fun_prop
  have sc : Continuous (scalarSlope t) := by unfold scalarSlope; fun_prop
  have du (v:V) : dualSize (D v) = scalarSlope t (avg v) := by
    change dualSize ((scalarSlope t (avg v)) • avg)=_
    rw [dual,scalarSlope,abs_of_pos (mul_pos ht (Real.exp_pos _))]
  refine ⟨curve t,D,by unfold curve; fun_prop,?_,law_ig _ cont (ig_curve t),?_,
    law_ig _ (cont.pow 2) (ig_curve_sq t),?_,?_⟩
  · intro v w
    have inn : HasDerivAt (fun s:ℝ => avg v+s*avg w) (avg w) 0 := by
      have hh := ((hasDerivAt_id (0:ℝ)).mul_const (avg w)).const_add (avg v)
      change HasDerivAt (fun s:ℝ => avg v + s*avg w) (1*avg w) 0 at hh
      rwa [one_mul] at hh
    have outer : HasDerivAt (curve t) (scalarSlope t (avg v)) (avg v+(0:ℝ)*avg w) := by simpa using curve_deriv t (avg v)
    have deriv := outer.comp 0 inn
    simpa [D,map_add,map_smul,smul_eq_mul,Function.comp_def,mul_comm] using deriv
  · rw [law_integral _ cont,mean_curve]
  · simp_rw [du]
    exact law_ig _ sc ((integrable_exp_mul_gaussianReal t).const_mul t)
  · simp_rw [du]
    rw [law_integral _ sc,law_integral (fun x => (curve t x)^2) (cont.pow 2),var_curve]
    unfold scalarSlope
    rw [integral_const_mul,exp_mean]
    exact big
