import OMAStatements.S_mo_444560

/-!
# Clipping need not preserve a Brownian time-change representation

Source: https://mathoverflow.net/questions/444560
Credit: @laurilehtinen

Fawen90 asked for the same Brownian driver in the two laws. Thomas Kojar
questioned the identification in the comments. The example uses strictly
positive speeds and realizes the original process by the given Brownian clock
pathwise. A cylinder with a negative quarter-time observation and a positive
time-one observation distinguishes the two clipped path laws.
-/

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace ClippedClock

noncomputable def early (t : ℝ≥0) : ℝ≥0 := min t 1 / 4
noncomputable def late (c t : ℝ≥0) : ℝ≥0 := early t + c^2*(t-1)

noncomputable def driver {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (c t : ℝ≥0) : Ω → ℝ :=
  (2-(c:ℝ)⁻¹) • B (early t) + (c:ℝ)⁻¹ • B (late c t)

private theorem mixedMin {s t : ℝ≥0} (hst : s ≤ t) (c : ℝ≥0) : min (late c s) (early t) = early s := by
  by_cases hs : s ≤ 1
  · have z := tsub_eq_zero_of_le hs
    simp only [late,z,mul_zero,add_zero,min_eq_left (show early s ≤ early t by unfold early; gcongr)]
  · have h : 1 ≤ s := le_of_not_ge hs
    have e : early s = early t := by simp [early,min_eq_right h,min_eq_right (h.trans hst)]
    rw [← e,min_eq_right (show early s ≤ late c s by simp [late])]

private theorem clockLength (c t : ℝ≥0) (hc : c ≠ 0) :
    4*(early t:ℝ) + (c:ℝ)⁻¹^2*((late c t:ℝ)-(early t:ℝ)) = t := by
  have rc : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  simp only [late,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_pow,add_sub_cancel_left]
  field_simp [rc]
  by_cases ht : t ≤ 1
  · simp [early,min_eq_left ht,tsub_eq_zero_of_le ht]; ring
  · have h : 1 ≤ t := le_of_not_ge ht
    simp [early,min_eq_right h,NNReal.coe_sub h]

theorem driverBrownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {c : ℝ≥0} (hc : c ≠ 0) :
    IsBrownianReal (driver B c) P := by
  classical
  have pre := hB.toIsPreBrownianReal
  let k := (c:ℝ)⁻¹
  let b := 2-k
  have g : IsGaussianProcess (driver B c) P := by
    apply pre.isGaussianProcess.of_isGaussianProcess
    intro t; let J : Finset ℝ≥0 := {early t,late c t}
    let i : J := ⟨early t,by simp [J]⟩
    let j : J := ⟨late c t,by simp [J]⟩
    refine ⟨J,b • ContinuousLinearMap.proj i + k • ContinuousLinearMap.proj j,fun ω => ?_⟩
    rfl
  have L (t : ℝ≥0) : MemLp (B t) 2 P := (pre.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  constructor
  · apply g.isPreBrownianReal_of_covariance
    · intro t; change (∫ ω, b * B (early t) ω + k * B (late c t) ω ∂P) = 0
      rw [integral_add ((pre.integrable_eval _).const_mul _) ((pre.integrable_eval _).const_mul _),
        integral_const_mul,integral_const_mul,pre.integral_eval,pre.integral_eval]; ring
    · intro s t hst
      have E : early s ≤ early t := by unfold early; gcongr
      have R : late c s ≤ late c t := by unfold late; gcongr
      have er : early s ≤ late c t := le_trans E (by simp [late])
      change cov[b • B (early s) + k • B (late c s), b • B (early t) + k • B (late c t); P] = _
      rw [covariance_add_left ((L _).const_smul _) ((L _).const_smul _)
        (((L _).const_smul _).add ((L _).const_smul _))]
      simp only [covariance_smul_left,covariance_add_right (L _) ((L _).const_smul _) ((L _).const_smul _),
        covariance_smul_right,pre.covariance_eval,min_eq_left E,min_eq_left R,min_eq_left er,mixedMin hst]
      convert clockLength c s hc using 1 <;> dsimp [b,k] <;> ring
  · filter_upwards [hB.cont] with ω hw
    change Continuous (fun t => b * B (early t) ω + k * B (late c t) ω)
    have e : Continuous early := by unfold early; fun_prop
    have l : Continuous (late c) := by unfold late; fun_prop
    exact (continuous_const.mul (hw.comp e)).add (continuous_const.mul (hw.comp l))

end ClippedClock
end

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace ClippedClock

/-- Pasting two copies of the same law along the same observable event keeps
that law, even when each branch is constructed on the same initial sample. -/
theorem pasteLaw {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (P : Measure Ω)
    {f g : Ω → S} (mf : Measurable f) (mg : Measurable g) (law : P.map f = P.map g)
    {A : Set S} (hA : MeasurableSet A) (agree : f ⁻¹' A = g ⁻¹' A) :
    P.map ((f ⁻¹' A).piecewise f g) = P.map g := by
  let E := f ⁻¹' A
  have me := mf hA
  have h1 : (P.restrict E).map f = (P.restrict E).map g := by
    change (P.restrict (f ⁻¹' A)).map f = _
    rw [← Measure.restrict_map mf hA,law,Measure.restrict_map mg hA,← agree]
  have split (h : Ω → S) (mh : Measurable h) : P.map h = (P.restrict E).map h + (P.restrict Eᶜ).map h := by
    rw [← Measure.map_add _ _ mh,Measure.restrict_add_restrict_compl me]
  rw [split _ (mf.piecewise me mg),split g mg,← h1]
  congr 1
  · apply Measure.map_congr; filter_upwards [ae_restrict_mem me] with w hw; exact piecewise_eq_of_mem _ _ _ hw
  · apply Measure.map_congr; filter_upwards [ae_restrict_mem me.compl] with w hw; exact piecewise_eq_of_notMem _ _ _ hw

noncomputable def selected {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0 :=
  if 0 < B (1/4) ω then 2 else 1

noncomputable def W {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  driver B (selected B ω) t ω

theorem driverAtOne {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (c : ℝ≥0) (w : Ω) :
    driver B c 1 w = 2 * B (1/4) w := by simp [driver,early,late,smul_eq_mul]; ring

theorem measurableDriver {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} (m : ∀ t, Measurable (B t))
    (c t : ℝ≥0) : Measurable (driver B c t) :=
  (measurable_const.mul (m _)).add (measurable_const.mul (m _))

theorem measurableW {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} (m : ∀ t, Measurable (B t))
    (t : ℝ≥0) : Measurable (W B t) := by
  have e : W B t = fun w => if 0 < B (1/4) w then driver B 2 t w else driver B 1 t w := by
    funext w; by_cases h : 0 < B (1/4) w <;> simp [W,selected,h,-one_div]
  rw [e]; exact Measurable.ite (measurableSet_lt measurable_const (m _)) (measurableDriver m _ _) (measurableDriver m _ _)

theorem switchBrownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (m : ∀ t, Measurable (B t)) : IsBrownianReal (W B) P := by
  let f (c : ℝ≥0) := fun w t => driver B c t w
  have mf (c) : Measurable (f c) := measurable_pi_lambda _ (measurableDriver m c)
  have law : P.map (f 2) = P.map (f 1) := by
    apply (map_eq_iff_forall_finset_map_restrict_eq (mf 2).aemeasurable (mf 1).aemeasurable).mpr
    intro I; exact ((driverBrownian hB (c:=2) (by norm_num)).hasLaw I).map_eq.trans
      ((driverBrownian hB (c:=1) one_ne_zero).hasLaw I).map_eq.symm
  let A := {x : ℝ≥0 → ℝ | 0 < x 1}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_pi_apply 1)
  have pre (c) : f c ⁻¹' A = {w | 0 < B (1/4) w} := by
    ext w; change 0 < driver B c 1 w ↔ _; rw [driverAtOne]; simp
  have paste := pasteLaw P (mf 2) (mf 1) law hA ((pre 2).trans (pre 1).symm)
  have path : (fun w t => W B t w) = (f 2 ⁻¹' A).piecewise (f 2) (f 1) := by
    rw [pre]; funext w t; by_cases h : 0 < B (1/4) w <;> simp [W,selected,Set.piecewise,h,f,-one_div]
  rw [← path] at paste
  have finiteLaw := (map_eq_iff_forall_finset_map_restrict_eq
    (measurable_pi_lambda _ (measurableW m)).aemeasurable (mf 1).aemeasurable).mp paste
  constructor
  · constructor; intro I
    exact ⟨(I.measurable_restrict.comp (measurable_pi_lambda _ (measurableW m))).aemeasurable,
      (finiteLaw I).trans ((driverBrownian hB (c:=1) one_ne_zero).hasLaw I).map_eq⟩
  · filter_upwards [(driverBrownian hB (c:=1) one_ne_zero).cont,
      (driverBrownian hB (c:=2) (by norm_num)).cont] with w h₁ h₂
    by_cases h : 0 < B (1/4) w
    · simpa only [W,selected,if_pos h] using h₂
    · simpa only [W,selected,if_neg h] using h₁

end ClippedClock
end

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace ClippedClock

abbrev Trajectory := ℝ≥0 → ℝ

def signs (x : Trajectory) : Prop := x (1/4) < 0 ∧ 0 < x 1

def sampleEvent (u : ℝ) : Set Trajectory := {x | signs x ∧ x 2 - x 1 ∈ Ioo 0 u}

theorem signMeas : MeasurableSet {x : Trajectory | signs x} :=
  (measurableSet_lt (measurable_pi_apply _) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_pi_apply _))

theorem sampleMeas (u : ℝ) : MeasurableSet (sampleEvent u) :=
  signMeas.inter (((measurable_pi_apply (2:ℝ≥0)).sub (measurable_pi_apply 1)) measurableSet_Ioo)

private theorem openNormal {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (h : a < b) :
    gaussianReal 0 v (Ioo a b) ≠ 0 := by
  intro e; exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr h)).ne' (gaussianReal_absolutelyContinuous' 0 hv e)

private theorem quarterPositive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) : P {w | signs (fun t => B t w)} ≠ 0 := by
  let q : ℝ≥0 := 1/4
  let D := fun w => B (q+3/4) w - B q w
  have joint : IndepFun (B q) D P := (hB.indepFun_shift q).symm.comp
    (measurable_pi_apply (⟨q,mem_Iic.mpr (le_refl q)⟩ : Iic q)) (measurable_pi_apply (3/4:ℝ≥0))
  let U := Ioo (-1/2:ℝ) 0; let V := Ioo (1:ℝ) 2
  have lo : P (B q ⁻¹' U) ≠ 0 := by
    change P {w | B q w ∈ U} ≠ 0
    rw [(hB.hasLaw_eval q).measure_eq (p:=fun x=>x∈U) measurableSet_Ioo]
    exact openNormal (by norm_num [q]) (by norm_num)
  have law : HasLaw D (gaussianReal 0 (3/4)) P := by
    exact (hB.shift q).hasLaw_eval (3/4)
  have hi : P (D ⁻¹' V) ≠ 0 := by
    change P {w | D w ∈ V} ≠ 0
    rw [law.measure_eq (p:=fun x=>x∈V) measurableSet_Ioo]; exact openNormal (by norm_num) (by norm_num)
  apply ne_of_gt
  apply lt_of_lt_of_le _ (measure_mono (s:=B q ⁻¹' U ∩ D ⁻¹' V) ?_)
  · rw [joint.measure_inter_preimage_eq_mul _ _ measurableSet_Ioo measurableSet_Ioo]
    exact pos_iff_ne_zero.mpr (mul_ne_zero lo hi)
  · intro w hw; refine ⟨hw.1.2,?_⟩
    have low : -1/2 < B q w := hw.1.1
    have rise : (1:ℝ) < B (q+3/4) w - B q w := hw.2.1
    have time : q+3/4 = 1 := by norm_num [q]
    rw [time] at rise; linarith

private theorem sampleMass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (u : ℝ) :
    P {w | (fun t => B t w) ∈ sampleEvent u} = P {w | signs (fun t => B t w)} * gaussianReal 0 1 (Ioo 0 u) := by
  let pastSigns : Set (Iic (1:ℝ≥0) → ℝ) := {x | x ⟨1/4,mem_Iic.mpr (by apply NNReal.coe_le_coe.mp; norm_num : (1/4:ℝ≥0) ≤ 1)⟩ < 0 ∧ 0 < x ⟨1,mem_Iic.mpr (le_refl (1:ℝ≥0))⟩}
  have ma : MeasurableSet pastSigns := (measurableSet_lt (measurable_pi_apply _) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_pi_apply _))
  let D := fun w => B 2 w - B 1 w
  have ind : IndepFun (fun w (i : Iic (1:ℝ≥0)) => B i w) D P := by
    simpa only [Function.comp_def,id_eq,one_add_one_eq_two,D] using
      (hB.indepFun_shift (1:ℝ≥0)).symm.comp measurable_id (measurable_pi_apply (1:ℝ≥0))
  have split := ind.measure_inter_preimage_eq_mul pastSigns (Ioo 0 u) ma measurableSet_Ioo
  have law : HasLaw D (gaussianReal 0 1) P := by
    simpa only [one_add_one_eq_two,D] using ((hB.shift 1).hasLaw_eval 1)
  have normal := law.measure_eq (p:=fun x => x∈Ioo 0 u) measurableSet_Ioo
  exact split.trans (congrArg (fun z => P {w | signs (fun t => B t w)} * z) normal)

theorem unequalRadii : gaussianReal 0 1 (Ioo 0 (1/2)) < gaussianReal 0 1 (Ioo 0 1) := by
  let μ := gaussianReal 0 1
  have pos : μ (Ioo (1/2) 1) ≠ 0 := openNormal one_ne_zero (by norm_num)
  have ds : Disjoint (Ioo (0:ℝ) (1/2)) (Ioo (1/2) 1) := disjoint_left.mpr fun _ a b => (not_lt.mpr a.2.le) b.1
  calc
    _ < μ (Ioo 0 (1/2)) + μ (Ioo (1/2) 1) := ENNReal.lt_add_right (measure_ne_top _ _) pos
    _ = _ := (measure_union ds measurableSet_Ioo).symm
    _ ≤ _ := measure_mono (union_subset (Ioo_subset_Ioo le_rfl (by norm_num)) (Ioo_subset_Ioo (by norm_num) le_rfl))

theorem separate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B V : ℝ≥0 → Ω → ℝ} (b : IsPreBrownianReal B P) (v : IsPreBrownianReal V P)
    (mb : ∀ t, Measurable (B t)) (mv : ∀ t, Measurable (V t))
    {Y Z : Ω → Trajectory} (my : Measurable Y) (mz : Measurable Z)
    (ey : ∀ w, Y w ∈ sampleEvent 1 ↔ (fun t => V t w) ∈ sampleEvent (1/2))
    (ez : ∀ w, Z w ∈ sampleEvent 1 ↔ (fun t => B t w) ∈ sampleEvent 1) : P.map Y ≠ P.map Z := by
  have same := (map_eq_iff_forall_finset_map_restrict_eq (measurable_pi_lambda _ mv).aemeasurable
    (measurable_pi_lambda _ mb).aemeasurable).mpr (fun I => (v.hasLaw I).map_eq.trans (b.hasLaw I).map_eq.symm)
  have signEq := congrArg (fun Q : Measure Trajectory => Q {x | signs x}) same
  simp only [Measure.map_apply (measurable_pi_lambda _ mv) signMeas,
    Measure.map_apply (measurable_pi_lambda _ mb) signMeas] at signEq
  have left : Y ⁻¹' sampleEvent 1 = {w | (fun t => V t w) ∈ sampleEvent (1/2)} := Set.ext ey
  have right : Z ⁻¹' sampleEvent 1 = {w | (fun t => B t w) ∈ sampleEvent 1} := Set.ext ez
  intro eq; have h := congrArg (fun Q : Measure Trajectory => Q (sampleEvent 1)) eq
  change (P.map Y) (sampleEvent 1) = (P.map Z) (sampleEvent 1) at h
  rw [Measure.map_apply my (sampleMeas _),Measure.map_apply mz (sampleMeas _),left,right,sampleMass v,sampleMass b] at h
  change P {w | signs (fun t => V t w)} = P {w | signs (fun t => B t w)} at signEq
  rw [signEq] at h
  exact (ENNReal.mul_lt_mul_right (quarterPositive b) (measure_ne_top _ _) unequalRadii).ne h

end ClippedClock
end

section
open MeasureTheory ProbabilityTheory Set OMA.S_mo_444560
open scoped NNReal ENNReal Classical Topology

namespace ClippedClock

noncomputable def speed {Ω : Type*} (a : ℝ≥0) (c : Ω → ℝ≥0) (t : ℝ≥0) (w : Ω) : ℝ≥0 :=
  if 1 < t then c w else a

noncomputable def stitched {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (c : Ω → ℝ≥0)
    (t : ℝ≥0) (w : Ω) : ℝ := a * U (min t 1) w + c w * (U t w - U (min t 1) w)

theorem progressiveSpeed {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m)
    (a : ℝ≥0) {c : Ω → ℝ≥0} (mc : Measurable[F 1] c) : IsProgressive F (speed a c) := by
  intro T
  by_cases h : 1 ≤ T
  · let : MeasurableSpace Ω := F T
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst))
      ((mc.mono (F.mono h) le_rfl).comp measurable_snd) measurable_const
  · have eq : (fun p : Iic T × Ω => speed a c p.1 p.2) = fun _ => a := by
      funext p; exact if_neg (not_lt.mpr (le_trans p.1.property (le_of_not_ge h)))
    rw [eq]; exact measurable_const

theorem localL2 {Ω : Type*} (a : ℝ≥0) (c : Ω → ℝ≥0) (w : Ω) (T : ℝ≥0) :
    MemLp (fun u : ℝ => (speed a c u.toNNReal w : ℝ)) 2 (volume.restrict (Icc 0 T)) := by
  have e : (fun u : ℝ => (speed a c u.toNNReal w : ℝ)) =
      (Ioi (1:ℝ)).piecewise (fun _ => (c w:ℝ)) (fun _ => (a:ℝ)) := by
    funext u; by_cases h : 1<u <;> simp [speed,Real.one_lt_toNNReal,Set.piecewise,h]
  rw [e]; exact MemLp.piecewise measurableSet_Ioi (memLp_const _) (memLp_const _)

private theorem constantInMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) :
    TendstoInMeasure P (fun _ : ℕ => f) Filter.atTop f := by intro ε hε; simp [not_le.mpr hε]

theorem integrated {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 m)
    {U : ℝ≥0 → Ω → ℝ} (zero : ∀ᵐ w ∂P, U 0 w = 0) (a : ℝ≥0) {c : Ω → ℝ≥0}
    (mc : Measurable[F 1] c) (bd : ∃ K : ℝ, ∀ w, |(c w:ℝ)-a| ≤ K) :
    Ito P F U (speed a c) (stitched U a c) := by
  let term : Term F := ⟨1,fun w => (c w:ℝ)-a,mc.coe_nnreal_real.sub measurable_const,bd⟩
  let S : Simple F := ⟨a,[term]⟩
  intro T; refine ⟨fun _ => S,?_,?_⟩
  · have sv (u : ℝ≥0) (w : Ω) : S.velocity u w = (speed a c u w : ℝ) := by
      by_cases h : 1<u <;> simp [S,term,Simple.velocity,speed,h]
    simp_rw [sv,sub_self]; simpa using constantInMeasure P (fun _ => (0:ℝ))
  · intro t _
    apply (constantInMeasure P (S.integral U t)).congr (fun _ => Filter.EventuallyEq.rfl)
    filter_upwards [zero] with w hw
    simp [S,term,Simple.integral,stitched,hw]; ring

theorem varianceClock {Ω : Type*} (a : ℝ≥0) (c : Ω → ℝ≥0) (t : ℝ≥0) (w : Ω) :
    clock (speed a c) t w = a^2*min t 1 + (c w)^2*(t-1) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (t:ℝ))
  have finite : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  have e : (fun u : ℝ => (speed a c u.toNNReal w : ℝ)^2) =
      fun u => (a:ℝ)^2 + (Ioi (1:ℝ)).indicator (fun _ => (c w:ℝ)^2-(a:ℝ)^2) u := by
    funext u; by_cases h : 1<u <;> simp [speed,Real.one_lt_toNNReal,Set.indicator,h]
  have integral : (∫ u in (0:ℝ)..(t:ℝ), (speed a c u.toNNReal w : ℝ)^2) =
       (a:ℝ)^2*t + ((c w:ℝ)^2-(a:ℝ)^2)*max ((t:ℝ)-1) 0 := by
    have nonneg : (0:ℝ) ≤ (t:ℝ) := t.property
    rw [intervalIntegral.integral_of_le nonneg,e,integral_add (integrable_const _ (μ:=μ))
      ((integrable_const _ (μ:=μ)).indicator measurableSet_Ioi),setIntegral_indicator measurableSet_Ioi,
      Ioc_inter_Ioi,setIntegral_const,setIntegral_const,Real.volume_real_Ioc_of_le nonneg,Real.volume_real_Ioc]
    simp [smul_eq_mul,mul_comm]
  rw [clock,integral]
  apply NNReal.coe_injective
  by_cases h : t ≤ 1
  · have h' : (t:ℝ) ≤ 1 := h
    simp [min_eq_left h,tsub_eq_zero_of_le h,max_eq_right (sub_nonpos.mpr h'),Real.coe_toNNReal]; positivity
  · have h' : 1 ≤ t := le_of_not_ge h
    have h'' : (1:ℝ) ≤ t := h'
    have alg : (a:ℝ)^2*t + ((c w:ℝ)^2-(a:ℝ)^2)*((t:ℝ)-1) = a^2 + (c w:ℝ)^2*((t:ℝ)-1) := by push_cast; ring
    rw [max_eq_left (sub_nonneg.mpr h''),alg,Real.coe_toNNReal _ (by positivity),min_eq_right h']
    simp [NNReal.coe_sub h']

end ClippedClock
end

section
open MeasureTheory ProbabilityTheory Set OMA.S_mo_444560
open scoped NNReal ENNReal Classical

namespace ClippedClock

private theorem driverBefore {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (c t : ℝ≥0) (h : t ≤ 1) (w : Ω) :
    driver B c t w = 2 * B (early t) w := by
  simp [driver,late,tsub_eq_zero_of_le h,smul_eq_mul]; ring

private theorem firstClock {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω) :
    clock (speed (1/2) (selected B)) t w = late (selected B w) t := by
  rw [varianceClock]; unfold late early; congr 1; ring

private theorem represents {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω) :
    stitched (W B) (1/2) (selected B) t w = B (clock (speed (1/2) (selected B)) t w) w := by
  let c := selected B w
  have np : (c:ℝ) ≠ 0 := by dsimp [c,selected]; split <;> norm_num
  have e : early (min t 1) = early t := by simp [early]
  rw [firstClock]
  change ((1/2:ℝ≥0):ℝ)*driver B c (min t 1) w + (c:ℝ)*(driver B c t w - driver B c (min t 1) w) = _
  rw [driverBefore B c _ (min_le_right _ _) w,e]; simp only [driver,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  push_cast; field_simp [np]; ring

private theorem lowBound {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (w : Ω) : 1 ≤ selected B w := by
  unfold selected; split <;> norm_num

private theorem clipped {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) :
    clip (speed (1/2) (selected B)) = speed 1 (selected B) := by
  funext t w; by_cases h : 1<t <;> simp only [clip,speed,if_pos,if_neg,h,max_eq_left (lowBound B w)]
  norm_num [max_def]

private theorem beforeY {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {t : ℝ≥0} (h : t ≤ 1) (w : Ω) :
    stitched (W B) 1 (selected B) t w = W B t w := by simp [stitched,min_eq_left h]

private theorem beforeZ {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {t : ℝ≥0} (h : t ≤ 1) (w : Ω) :
    B (clock (speed 1 (selected B)) t w) w = B t w := by
  simp [varianceClock,min_eq_left h,tsub_eq_zero_of_le h]

theorem solution : type_of% @OMA.S_mo_444560.main := by
  intro Ω m P _ B brown mb
  let V := W B
  let c := selected B
  let v := speed (1/2) c
  let Y := stitched V 1 c
  let Z := fun t w => B (clock (speed 1 c) t w) w
  let mw (t) : StronglyMeasurable (V t) := (measurableW mb t).stronglyMeasurable
  let F := Filtration.natural V mw
  have bV := switchBrownian brown mb
  have cq : ∀ w, (0 < V 1 w ↔ 0 < B (1/4) w) := by
    intro w; change 0 < driver B _ 1 w ↔ _; rw [driverAtOne]; simp
  have mc : Measurable[F 1] c := by
    have e : c = fun w => if 0 < V 1 w then 2 else 1 := by
      funext w; simp only [c,selected,cq]
    rw [e]; exact Measurable.ite (measurableSet_lt measurable_const (Filtration.stronglyAdapted_natural mw 1).measurable) measurable_const measurable_const
  have bd (a : ℝ≥0) : ∃ K : ℝ, ∀ w, |(c w:ℝ)-a| ≤ K := by
    refine ⟨2+a,fun w => ?_⟩
    have nonneg := a.coe_nonneg
    dsimp [c,selected]; split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  refine ⟨V,mw,v,v,stitched V (1/2) c,Y,bV,progressiveSpeed F _ mc,?_,?_,
    integrated P F bV.eval_zero_ae_eq_zero _ mc (bd _),?_,?_,?_⟩
  · intro w t; have pos : 0 < v t w := by
      dsimp [v,speed,c,selected]; split <;> first | positivity | split <;> norm_num
    exact ⟨pos,pos⟩
  · intro w T; exact ⟨localL2 _ _ _ _, localL2 _ _ _ _⟩
  · change Ito P F V (clip (speed (1/2) (selected B))) Y
    rw [clipped]; exact integrated P F bV.eval_zero_ae_eq_zero _ mc (bd _)
  · congr 1; funext t w; exact represents B t w
  · change processLaw P Y ≠ processLaw P (fun t w => B (clock (clip (speed (1/2) (selected B))) t w) w)
    rw [clipped]
    have mY : Measurable (fun w t => Y t w) := by
      apply measurable_pi_lambda; intro t
      exact (measurable_const.mul (measurableW mb _)).add
        ((mc.mono (F.le 1) le_rfl).coe_nnreal_real.mul ((measurableW mb _).sub (measurableW mb _)))
    have mZ : Measurable (fun w t => Z t w) := by
      apply measurable_pi_lambda; intro t
      let a (j : ℝ≥0) := (1:ℝ≥0)^2*min t 1 + j^2*(t-1)
      have e : Z t = fun w => if 0 < B (1/4) w then B (a 2) w else B (a 1) w := by
        funext w; by_cases h : 0 < B (1/4) w <;> simp [Z,varianceClock,c,selected,h,a,-one_div]
      rw [e]; exact Measurable.ite (measurableSet_lt measurable_const (mb _)) (mb _) (mb _)
    apply separate brown.toIsPreBrownianReal bV.toIsPreBrownianReal mb (measurableW mb) mY mZ
    · intro w
      have qle : (1/4:ℝ≥0) ≤ 1 := by apply NNReal.coe_le_coe.mp; norm_num
      change (Y (1/4) w < 0 ∧ 0 < Y 1 w) ∧ Y 2 w - Y 1 w ∈ Ioo 0 1 ↔ _
      dsimp only [Y,V,c]; rw [beforeY B qle,beforeY B le_rfl]
      change (_ ∧ _) ∧ _ ↔ (_ ∧ _) ∧ _
      constructor <;> rintro ⟨hs,hi⟩ <;> refine ⟨hs,?_⟩
      all_goals
        have high := (cq w).mp hs.2
        have pick : selected B w = 2 := if_pos high
        simp only [stitched,pick,NNReal.coe_one,NNReal.coe_ofNat,one_mul,min_eq_right (by norm_num : (1:ℝ≥0) ≤ 2),Set.mem_Ioo] at hi ⊢
        constructor <;> linarith [hi.1,hi.2]
    · intro w
      have qle : (1/4:ℝ≥0) ≤ 1 := by apply NNReal.coe_le_coe.mp; norm_num
      change (Z (1/4) w < 0 ∧ 0 < Z 1 w) ∧ Z 2 w - Z 1 w ∈ Ioo 0 1 ↔ _
      dsimp only [Z,c]; rw [beforeZ B qle,beforeZ B le_rfl]
      change (_ ∧ _) ∧ _ ↔ (_ ∧ _) ∧ _
      constructor <;> rintro ⟨hs,hi⟩ <;> refine ⟨hs,?_⟩
      all_goals
        have pick : selected B w = 1 := if_neg (not_lt.mpr hs.1.le)
        simpa [varianceClock,pick] using hi

end ClippedClock
end

theorem OMA.solution : type_of% @OMA.S_mo_444560.main := ClippedClock.solution
