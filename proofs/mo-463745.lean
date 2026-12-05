import OMAStatements.S_mo_463745

open Real Set MeasureTheory Filter intervalIntegral OMA.S_mo_463745
open scoped Topology

namespace Radial

noncomputable def g (x : ℝ) := 3*cos x^2-1
noncomputable def dg (x : ℝ) := -6*cos x*sin x
noncomputable def flux (x : ℝ) := sin x*dg x

lemma gder (x : ℝ) : HasDerivAt g (dg x) x := by
  unfold g dg
  apply ((((hasDerivAt_cos x).pow 2).const_mul 3).sub_const 1).congr_deriv; norm_num <;> ring

lemma fluxder (x : ℝ) : HasDerivAt flux (-6*(g x*sin x)) x := by
  unfold flux dg g
  apply ((hasDerivAt_sin x).mul (((hasDerivAt_cos x).const_mul (-6)).mul (hasDerivAt_sin x))).congr_deriv
  dsimp
  nlinarith [congrArg (fun q : ℝ => sin x*q) (sin_sq_add_cos_sq x)]

lemma profile : J g = 0 ∧ J (fun r => (g r)^2) = 4/5 ∧ J (fun r => (dg r)^2) = 24/5 := by
  have calcInt (F d : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (d x*sin x) x) (hc : Continuous d) :
      J d = F (π/2)-F 0 := integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
        ((hc.mul continuous_sin).intervalIntegrable _ _)
  have h0 := calcInt (fun x => -(cos x)^3+cos x) g (by
    intro x; unfold g
    apply (((hasDerivAt_cos x).pow 3).neg.add (hasDerivAt_cos x)).congr_deriv; norm_num <;> ring) (by unfold g; fun_prop)
  have h1 := calcInt (fun x => (-9/5)*cos x^5+2*cos x^3-cos x) (fun x => g x^2) (by
    intro x; unfold g
    apply (((((hasDerivAt_cos x).pow 5).const_mul (-9/5)).add (((hasDerivAt_cos x).pow 3).const_mul 2)).sub (hasDerivAt_cos x)).congr_deriv; norm_num <;> ring) (by unfold g; fun_prop)
  have h2 := calcInt (fun x => (-12)*cos x^3+(36/5)*cos x^5) (fun x => dg x^2) (by
    intro x; unfold dg
    apply ((((hasDerivAt_cos x).pow 3).const_mul (-12)).add (((hasDerivAt_cos x).pow 5).const_mul (36/5))).congr_deriv
    dsimp
    nlinarith [congrArg (fun q : ℝ => 36*cos x^2*sin x*q) (sin_sq_add_cos_sq x)]) (by unfold dg; fun_prop)
  norm_num only [cos_zero,cos_pi_div_two] at h0 h1 h2
  norm_num at h0 h1 h2 ⊢
  exact ⟨h0,h1,h2⟩

lemma bound (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hmean : J f=0) :
    J (fun x => f x^2) ≤ 1/6*J (fun x => deriv f x^2) := by
  let b := π/2
  let c := arccos (1/Real.sqrt 3)
  have ht : 0 < 1/Real.sqrt 3 := by positivity
  have ht' : 1/Real.sqrt 3 < 1 := by rw [div_lt_one (by positivity)]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hc : 0<c := arccos_pos.mpr ht'
  have hcb : c<b := arccos_lt_pi_div_two.mpr ht
  have hcos : cos c = 1/Real.sqrt 3 := cos_arccos (by linarith) ht'.le
  have hgc : g c=0 := by unfold g; rw [hcos]; field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have hdc : dg c ≠ 0 := by
    have hs := sin_pos_of_pos_of_lt_pi hc (show c < π by dsimp [b] at hcb; linarith [pi_pos])
    unfold dg; rw [hcos]; positivity
  have gn {x : ℝ} (hx : x ∈ Icc 0 b) (hne : x ≠ c) : g x ≠ 0 := by
    intro hz
    have hxp : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,pi_pos],hx.2⟩
    apply hne
    apply strictAntiOn_cos.injOn (show x ∈ Icc 0 π from ⟨hx.1,by dsimp [b] at hx; linarith [hx.2,pi_pos]⟩)
      (show c ∈ Icc 0 π from ⟨hc.le,by dsimp [b] at hcb; linarith [pi_pos]⟩)
    unfold g at hz hgc
    nlinarith [hcos ▸ ht,sq_nonneg (cos x-cos c)]
  let u := fun x => f x-f c
  let k := fun x => (deriv f x^2-6*u x^2)*sin x
  let H := fun x => flux x * u x*dslope f c x / dslope g c x
  let D := fun x => (∫ y in (0:ℝ)..x, k y)-H x
  have df (x : ℝ) := (hf.differentiable (by norm_num) x).hasDerivAt
  have hk : Continuous k := by dsimp [k,u]; fun_prop (disch := first | exact hf.continuous | exact hf.continuous_deriv (by norm_num))
  have dI (x : ℝ) := integral_hasDerivAt_right (a := (0:ℝ)) (b := x) (hk.intervalIntegrable _ _)
    hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have heq {x : ℝ} (hn : x ≠ c) : H x = flux x*u x^2/g x := by
    simp only [H,dslope_of_ne _ hn,slope_def_field,hgc,sub_zero,u]
    field_simp [sub_ne_zero.mpr hn] <;> ring
  have hdcont : ContinuousOn D (Icc 0 b) := by
    intro x hx
    apply (dI x).continuousAt.continuousWithinAt.sub
    dsimp [H]
    apply ContinuousWithinAt.div
    · apply ContinuousWithinAt.mul
      · apply ContinuousWithinAt.mul
        · exact (fluxder x).continuousAt.continuousWithinAt
        · exact ((df x).sub_const _).continuousAt.continuousWithinAt
      · by_cases e : x=c
        · subst x; exact (continuousAt_dslope_same.mpr (df c).differentiableAt).continuousWithinAt
        · exact ((continuousAt_dslope_of_ne e).mpr (df x).continuousAt).continuousWithinAt
    · by_cases e : x=c
      · subst x; exact (continuousAt_dslope_same.mpr (gder c).differentiableAt).continuousWithinAt
      · exact ((continuousAt_dslope_of_ne e).mpr (gder x).continuousAt).continuousWithinAt
    · by_cases e : x=c
      · subst x; simpa [dslope_same,(gder c).deriv] using hdc
      · simp [dslope_of_ne _ e,slope_def_field,hgc,gn hx e,sub_ne_zero.mpr e]
  have dD {x : ℝ} (hx : x ∈ Icc 0 b) (hn : x ≠ c) :
      HasDerivAt D (sin x*(deriv f x-dg x*u x/g x)^2) x := by
    have hu := (df x).sub_const (f c)
    have hd := (dI x).sub ((((fluxder x).mul (hu.pow 2)).div (gder x) (gn hx hn)))
    apply (hd.congr_of_eventuallyEq (f₁ := D) (by
      filter_upwards [eventually_ne_nhds hn] with y hy
      change _-H y = _
      rw [heq hy]
      rfl)).congr_deriv
    dsimp [k,flux,u]
    field_simp [gn hx hn] <;> ring
  have mono (a t : ℝ) (hs : Icc a t ⊆ Icc 0 b) (hc' : c ∉ Ioo a t) :
      MonotoneOn D (Icc a t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => sin x*(deriv f x-dg x*u x/g x)^2)
      (convex_Icc ..) (hdcont.mono hs)
    · intro x hx; rw [interior_Icc] at hx
      exact (dD (hs (Ioo_subset_Icc_self hx)) (fun h => hc' (h ▸ hx))).hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx
      obtain ⟨hx0,hxb⟩ := hs (Ioo_subset_Icc_self hx)
      exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hx0 (by dsimp [b] at hxb; linarith [pi_pos])) (sq_nonneg _)
  have hl := mono 0 c (Icc_subset_Icc_right hcb.le) (by simp)
  have hr := mono c b (Icc_subset_Icc_left hc.le) (by simp)
  have hdb := (hl (left_mem_Icc.mpr hc.le) (right_mem_Icc.mpr hc.le) hc.le).trans
    (hr (left_mem_Icc.mpr hcb.le) (right_mem_Icc.mpr hcb.le) hcb.le)
  have hK : 0 ≤ ∫ x in (0:ℝ)..b, k x := by simpa [D,H,flux,dg,b] using hdb
  have eqk (x : ℝ) : k x = deriv f x^2*sin x - 6*(f x^2*sin x) + (12*f c)*(f x*sin x) - (6*f c^2)*sin x := by dsimp [k,u]; ring
  have hc1 := hf.continuous
  have hc2 := hf.continuous_deriv (by norm_num)
  simp only [eqk] at hK
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_add,intervalIntegral.integral_sub] at hK <;> try (apply Continuous.intervalIntegrable; fun_prop)
  simp only [intervalIntegral.integral_const_mul] at hK
  change (∫ x in 0..b, f x*sin x)=0 at hmean
  unfold J
  dsimp [b] at hK hmean
  rw [hmean,integral_sin] at hK
  simp at hK
  nlinarith [sq_nonneg (f c)]

end Radial

open Radial in
theorem OMA.solution : type_of% @OMA.S_mo_463745.main := by
  refine ⟨⟨by norm_num,fun f hf hm => bound f hf hm⟩,?_⟩
  intro C hC
  obtain ⟨hm,hn,he⟩ := profile
  have h := hC.2 g (by unfold g; fun_prop) hm
  have eqd : deriv g = dg := funext (fun x => (gder x).deriv)
  simp only [eqd,hn,he] at h
  linarith
