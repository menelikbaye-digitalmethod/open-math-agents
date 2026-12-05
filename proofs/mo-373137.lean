import OMAStatements.S_mo_373137

/-! A compactly supported primitive of translated integrable pulses gives an explicit Sobolev counterexample. -/

section
open MeasureTheory Set
noncomputable section
namespace OMA.S_mo_373137

def SobolevRep (u g : ℝ → ℝ) : Prop :=
  MemLp u 2 volume ∧ MemLp u ⊤ volume ∧ MemLp g 2 volume ∧
  ∀ a b : ℝ, u b - u a = ∫ y in a..b, g y

end OMA.S_mo_373137
end

section
open MeasureTheory Set intervalIntegral
open scoped ENNReal
noncomputable section
namespace OMA.S_mo_373137

def pulse (x : ℝ) : ℝ :=
  (Ioo (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) x +
    (Ioo (0:ℝ) 1).indicator (fun y : ℝ => y ^ (-1/4:ℝ)) x -
    (Ioo (-3:ℝ) (-2)).indicator (fun _ => (1:ℝ)) x

def grad (x : ℝ) := pulse x - pulse (x-4)
def u (x : ℝ) : ℝ := ∫ y in x-4..x, pulse y

lemma pulse_classes : Integrable pulse ∧ MemLp pulse 2 volume := by
  let S := Ioo (0:ℝ) 1
  let f := fun x : ℝ => x^(-1/4:ℝ)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hs : MeasurableSet S := measurableSet_Ioo
  have h1 : IntegrableOn f S := (integrableOn_Ioo_rpow_iff zero_lt_one).2 (by norm_num)
  have h2 : MemLp f 2 (volume.restrict S) := by
    apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    have hp : IntegrableOn (fun x : ℝ => x^(-1/2:ℝ)) S :=
      (integrableOn_Ioo_rpow_iff zero_lt_one).2 (by norm_num)
    apply hp.congr_fun _ hs
    intro x hx
    change x^(-1/2:ℝ) = (x^(-1/4:ℝ))^2
    rw [← Real.rpow_mul_natCast (show 0≤x from hx.1.le)]
    norm_num
  have hc (p : ℝ≥0∞) := memLp_indicator_const (μ:=volume) p (measurableSet_Ioo (a:=(-1:ℝ)) (b:=1))
    (1:ℝ) (Or.inr (by simp [Real.volume_Ioo]))
  have hd (p : ℝ≥0∞) := memLp_indicator_const (μ:=volume) p (measurableSet_Ioo (a:=(-3:ℝ)) (b:= -2))
    (1:ℝ) (Or.inr (by simp [Real.volume_Ioo]))
  exact ⟨((memLp_one_iff_integrable.mp (hc 1)).add ((integrable_indicator_iff hs).2 h1)).sub
      (memLp_one_iff_integrable.mp (hd 1)),
    ((hc 2).add ((memLp_indicator_iff_restrict hs).2 h2)).sub (hd 2)⟩

lemma grad_integrable : Integrable grad := pulse_classes.1.sub (pulse_classes.1.comp_sub_right 4)

lemma grad_L2 : MemLp grad 2 volume := by
  have h := pulse_classes.2.comp_measurePreserving (measurePreserving_add_right volume (-4:ℝ))
  exact pulse_classes.2.sub h

lemma pulse_zero {x : ℝ} (hx : x≤ -3 ∨ 1≤x) : pulse x=0 := by
  have h : x∉Ioo (-1:ℝ) 1 := by rcases hx with h|h <;> simp [Set.mem_Ioo] <;> grind
  have h' : x∉Ioo (0:ℝ) 1 := by rcases hx with h|h <;> simp [Set.mem_Ioo] <;> grind
  have h'' : x∉Ioo (-3:ℝ) (-2) := by rcases hx with h|h <;> simp [Set.mem_Ioo] <;> grind
  simp [pulse,h,h',h'']

lemma grad_local {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : 1 ≤ grad x := by
  rw [grad,pulse_zero (x:=x-4) (.inl (by linarith [hx.2])),sub_zero]
  unfold pulse
  have hneg : x ∉ Ioo (-3:ℝ) (-2) := by simp [Set.mem_Ioo]; grind [hx.1]
  rw [indicator_of_mem hx,indicator_of_notMem hneg, sub_zero]
  by_cases h : x∈Ioo (0:ℝ) 1
  · rw [indicator_of_mem h]; exact le_add_of_nonneg_right (Real.rpow_nonneg h.1.le _)
  · simp [h]

lemma grad_value {y : ℝ} (hy : y∈Ioo (0:ℝ) 1) : grad y = 1+y^(-1/4:ℝ) := by
  have hy' : y∈Ioo (-1:ℝ) 1 := ⟨by linarith [hy.1],hy.2⟩
  rw [grad,pulse_zero (x:=y-4) (.inl (by linarith [hy.2])),sub_zero]
  have hneg : y ∉ Ioo (-3:ℝ) (-2) := by simp [Set.mem_Ioo]; grind [hy.1]
  simp [pulse,hy,hy',hneg]

lemma u_primitive (x : ℝ) : u x = (∫ y in 0..x, pulse y) - (∫ y in 0..x-4, pulse y) := by
  rw [integral_interval_sub_left pulse_classes.1.intervalIntegrable pulse_classes.1.intervalIntegrable]
  rfl

lemma u_cont : Continuous u := by
  have h := continuous_primitive (fun _ _ => pulse_classes.1.intervalIntegrable) 0
  rw [funext u_primitive]
  exact h.sub (h.comp (continuous_id.sub (continuous_const (y:=4))))

lemma u_outside {x : ℝ} (hx : x ∉ Icc (-3:ℝ) 5) : u x = 0 := by
  apply integral_zero_ae
  apply Filter.Eventually.of_forall
  intro y hy
  have hy' : y∈Ioc (x-4) x := by simpa [uIoc_of_le (show x-4≤x by linarith)] using hy
  apply pulse_zero
  simp only [mem_Icc,not_and_or,not_le] at hx
  rcases hx with h | h
  · left; linarith [hy'.2]
  · right; linarith [hy'.1]

lemma u_compact : HasCompactSupport u := HasCompactSupport.intro isCompact_Icc (fun _ h => u_outside h)

lemma increments (a b : ℝ) : u b - u a = ∫ y in a..b, grad y := by
  rw [u_primitive,u_primitive]
  unfold grad
  rw [integral_sub pulse_classes.1.intervalIntegrable (pulse_classes.1.comp_sub_right 4).intervalIntegrable,
      integral_comp_sub_right]
  have h (c d : ℝ) := integral_interval_sub_left (f:=pulse) (μ:=volume) (a:=0) (b:=d) (c:=c)
    pulse_classes.1.intervalIntegrable pulse_classes.1.intervalIntegrable
  linarith only [h a b,h (a-4) (b-4)]

lemma strict_local : StrictMonoOn u (Ioo (-1:ℝ) 1) := by
  intro x hx y hy hxy
  have h := @integral_mono_on (fun _ : ℝ => (1:ℝ)) grad x y volume hxy.le
    intervalIntegrable_const grad_integrable.intervalIntegrable
    (fun z hz => grad_local ⟨lt_of_lt_of_le hx.1 hz.1,lt_of_le_of_lt hz.2 hy.2⟩)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,←increments] at h
  linarith

lemma u_sobolev : SobolevRep u grad :=
  ⟨u_cont.memLp_of_hasCompactSupport u_compact,u_cont.memLp_of_hasCompactSupport u_compact,
    grad_L2,increments⟩
end OMA.S_mo_373137
end

section
open MeasureTheory Set intervalIntegral
noncomputable section
namespace OMA.S_mo_373137
lemma u_zero : u 0 = 0 := by
  let f : ℝ → ℝ := (Ioc (-1:ℝ) 0).indicator fun _ => 1
  let g : ℝ → ℝ := (Ioo (-3:ℝ) (-2)).indicator fun _ => 1
  have i1 : Integrable f := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by simp [Real.volume_Ioc]))
  have i2 : Integrable g := (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (by simp [Real.volume_Ioo]))
  have h : u 0 = ∫ y in (-4:ℝ)..0, f y - g y := by
    unfold u; rw [zero_sub]
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy' : y≤0 := (uIcc_of_le (show (-4:ℝ)≤0 by norm_num) ▸ hy).2
    have hn : y∉Ioo (0:ℝ) 1 := fun e => hy'.not_gt e.1
    have h : (y∈Ioo (-1:ℝ) 1) ↔ y∈Ioc (-1:ℝ) 0 := by simp [Set.mem_Ioo,Set.mem_Ioc]; grind
    by_cases h' : y∈Ioc (-1:ℝ) 0
    · simp [pulse,h.mpr h',hn,h',f,g]
    · simp [pulse,mt h.mp h',hn,h',f,g]
  have sf : Function.support f ⊆ Ioc (-4:ℝ) 0 := by
    apply Set.Subset.trans (Set.support_indicator_subset ..)
    intro x hx; exact ⟨by linarith [hx.1],hx.2⟩
  have sg : Function.support g ⊆ Ioc (-4:ℝ) 0 := by
    apply Set.Subset.trans (Set.support_indicator_subset ..)
    intro x hx; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [h,intervalIntegral.integral_sub i1.intervalIntegrable i2.intervalIntegrable,
     integral_eq_integral_of_support_subset sf,integral_eq_integral_of_support_subset sg]
  norm_num [f,g, MeasureTheory.integral_indicator,measurableSet_Ioc,measurableSet_Ioo,Real.volume_real_Ioc,Real.volume_real_Ioo]
end OMA.S_mo_373137
end

section
open MeasureTheory Set intervalIntegral
noncomputable section
namespace OMA.S_mo_373137

lemma u_eq_primitive (a : ℝ) : u = fun x => (∫ y in a..x, grad y) + u a := by
  funext x
  rw [←increments]
  ring

lemma u_ac (a b : ℝ) : AbsolutelyContinuousOnInterval u a b := by
  rw [u_eq_primitive a]
  exact (grad_integrable.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
     (left_mem_uIcc : a∈uIcc a b)).add (contDiffOn_const (n:=1) (𝕜:=ℝ)).absolutelyContinuousOnInterval

lemma u_ae : ∀ᵐ x, HasDerivAt u (grad x) x := by
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral grad_integrable.locallyIntegrable] with x hx
  exact (u_eq_primitive 0).symm ▸ (hx 0).add_const (u 0)

lemma grad_outside {x : ℝ} (hx : x ∉ Ioc (-4:ℝ) 6) : grad x = 0 := by
  simp only [mem_Ioc,not_and_or,not_lt,not_le] at hx
  rw [grad,pulse_zero (by grind),pulse_zero (by grind),sub_self]

lemma u_weak : WeakDeriv u grad := by
  intro φ hφ _
  have hv (x : ℝ) (hx : x ∉ Ioc (-4:ℝ) 6) : u x = 0 :=
    u_outside (by simp [Set.mem_Ioc,Set.mem_Icc] at hx ⊢; grind)
  have hL : Function.support (fun x => u x * deriv φ x) ⊆ Ioc (-4:ℝ) 6 := by
    intro x hx; by_contra hh; exact hx (by simp [hv x hh])
  have hR : Function.support (fun x => grad x * φ x) ⊆ Ioc (-4:ℝ) 6 := by
    intro x hx; by_contra hh; exact hx (by simp [grad_outside hh])
  rw [←integral_eq_integral_of_support_subset hL, ←integral_eq_integral_of_support_subset hR]
  have he : (∫ x in (-4:ℝ)..6, deriv u x * φ x) = ∫ x in (-4:ℝ)..6, grad x * φ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [u_ae] with x hx
    exact fun _ => by rw [hx.deriv]
  rw [(u_ac (-4) 6).integral_mul_deriv_eq_deriv_mul hφ.contDiffOn.absolutelyContinuousOnInterval,
    he,u_outside (x:=6) (by norm_num),u_outside (x:= -4) (by norm_num)]
  ring

lemma w12 : W12Bounded u grad := ⟨u_sobolev.1,u_sobolev.2.1,grad_L2,u_weak⟩

lemma W12Bounded.neg {v g : ℝ → ℝ} (h : W12Bounded v g) : W12Bounded (-v) (-g) := by
  refine ⟨h.1.neg,h.2.1.neg,h.2.2.1.neg,fun φ hφ hc => ?_⟩
  simpa [Pi.neg_apply,neg_mul,MeasureTheory.integral_neg] using congrArg Neg.neg (h.2.2.2 φ hφ hc)

end OMA.S_mo_373137
end

section
open MeasureTheory Set
namespace OMA.S_mo_373137
theorem blows_cusp (u g : ℝ → ℝ) (hmono : StrictMonoOn u (Ioo (-1) 1))
    (hg : ∀ y ∈ Ioo (0:ℝ) 1, g y = 1 + y^(-1/4:ℝ)) (hint : Integrable g)
    (x : ℝ) (hx : x ∈ Ioo (-1/4:ℝ) 0) : Blows u g (u 0) x := by
  intro M
  let b := |M| + 2
  have hb : 0 < b := by dsimp [b]; positivity
  let δ := min (1/4 : ℝ) (b ^ (-4:ℝ))
  have hd : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hb _)
  have hd4 : δ ≤ 1/4 := min_le_left _ _
  have heq : slice u (u 0) x (δ-x) = Ico 0 δ := by
    have hx' := hx.1
    have hx'' := hx.2
    ext y
    simp only [slice, Real.ball_eq_Ioo, mem_inter_iff, mem_Ioo, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,hu⟩
      have hy : y ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
      have hy0 : 0 ≤ y := by
        by_contra! hneg
        exact (not_lt_of_ge hu) (hmono hy (by norm_num) hneg)
      exact ⟨hy0,by linarith⟩
    · rintro ⟨hy,hy'⟩
      refine ⟨⟨by linarith, by linarith⟩,hmono.monotoneOn (by norm_num) ⟨by linarith,by linarith⟩ hy⟩
  have hvol : volume.real (Ico (0:ℝ) δ) = δ := by rw [Real.volume_real_Ico_of_le hd.le,sub_zero]
  refine ⟨δ-x,sub_pos.mpr (lt_trans hx.2 hd),?_,?_⟩
  · rw [heq,hvol]; exact hd
  rw [heq,hvol]
  have hm : M < b := by dsimp [b]; linarith [le_abs_self M]
  have hlow : ∀ᵐ y ∂volume.restrict (Ico (0:ℝ) δ), b ≤ |g y| := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ico,
      ae_restrict_of_ae (s:=Ico (0:ℝ) δ) (volume.ae_ne (0:ℝ))] with y hy hy0
    have hypos := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    have hpow : b ≤ y ^ (-1/4:ℝ) := by
      calc
        b = (b ^ (-4:ℝ)) ^ (-1/4:ℝ) := by rw [← Real.rpow_mul hb.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hypos (le_trans hy.2.le (min_le_right _ _)) (by norm_num)
    rw [hg y ⟨hypos,lt_trans hy.2 (by linarith)⟩, abs_of_nonneg (by positivity)]
    linarith
  have hconst : IntegrableOn (fun _ : ℝ => b) (Ico (0:ℝ) δ) :=
    integrableOn_const (hs := by simp)
  have hh := integral_mono_ae hconst hint.abs.integrableOn hlow
  rw [setIntegral_const,smul_eq_mul,hvol] at hh
  exact (mul_lt_mul_of_pos_right hm hd).trans_le (by simpa [mul_comm] using hh)
end OMA.S_mo_373137
end

section
open MeasureTheory Set
noncomputable section
namespace OMA.S_mo_373137

lemma failure_of_interval (P : ℝ → ℝ → Prop) (h : ∀ x ∈ Ioo (-1/4:ℝ) 0, P 0 x) :
    Failure P := by
  refine ⟨h,fun a b ha hb E he => ?_⟩
  have hi : Ioo (-1/4:ℝ) 0 ⊆ E := fun x hx => he 0 ⟨ha,hb⟩ x (h x hx)
  have hJ : (Ioo (-1/4:ℝ) 0).Nonempty := nonempty_Ioo.mpr (by norm_num)
  refine ⟨(isOpen_Ioo.measure_pos volume hJ).trans_le (measure_mono hi),fun hd => ?_⟩
  obtain ⟨x,hx,hc⟩ := hd.inter_open_nonempty _ isOpen_Ioo hJ
  exact hc (hi hx)

lemma full : ∃ (v g : ℝ → ℝ), HasCompactSupport v ∧ W12Bounded v g ∧
    W12Bounded (-v) (-g) ∧ Failure (BlowsBelow (-v) (-g)) ∧ Failure (Blows v g) := by
  have h (x : ℝ) (hx : x∈Ioo (-1/4:ℝ) 0) : Blows u grad 0 x := by
    simpa only [u_zero] using blows_cusp u grad strict_local (fun _ => grad_value) grad_integrable x hx
  refine ⟨u,grad,u_compact,w12,w12.neg,failure_of_interval _ ?_,failure_of_interval _ h⟩
  intro x hx
  simpa only [BlowsBelow,Pi.neg_apply,neg_nonpos,abs_neg,Blows,slice] using h x hx
end OMA.S_mo_373137
end

theorem OMA.solution : type_of% @OMA.S_mo_373137.main := OMA.S_mo_373137.full
