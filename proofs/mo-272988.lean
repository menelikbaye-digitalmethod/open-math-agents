import OMAStatements.S_mo_272988

/- Suracha Bosunoi posed the question on 2017-06-25. There were no
displayed answers or comments. The two-cusp counterexample and the
formalization are this submission's own. -/

open Set Filter MeasureTheory Complex Metric
open scoped Topology BigOperators Interval Real

namespace TwoCusps

abbrev D := ball (0:ℂ) 1
abbrev K := closedBall (0:ℂ) 1
noncomputable def p (w : ℂ) := w - w^3/3
noncomputable def h (w : ℂ) := Complex.sqrt (1-w^2)
noncomputable def d (w : ℂ) := 1-w^2/3
noncomputable def l (a w : ℂ) := 1-(w^2+w*a+a^2)/3

theorem normK {w : ℂ} (hw : w ∈ K) : ‖w‖ ≤ 1 := by simpa [K] using hw
theorem normD {w : ℂ} (hw : w ∈ D) : ‖w‖ < 1 := by simpa [D] using hw
theorem zeroD : (0:ℂ) ∈ D := by simp [D]

theorem pd (w : ℂ) : HasDerivAt p (1-w^2) w := by
  have hh := (hasDerivAt_id w).sub (((hasDerivAt_id w).pow 3).div_const (3:ℂ))
  change HasDerivAt p (1-(3:ℂ)*w^2*1/3) w at hh
  rwa [show (1-(3:ℂ)*w^2*1/3) = 1-w^2 by ring] at hh

theorem re_one {z : ℂ} (hn : ‖z‖ ≤ 1) (hr : 1 ≤ z.re) : z = 1 := by
  have re : z.re = 1 := le_antisymm (z.re_le_norm.trans hn) hr
  have hi : |z.re| = ‖z‖ := by rw [re,abs_one]; linarith [z.re_le_norm]
  exact Complex.ext re (Complex.abs_re_eq_norm.mp hi)

theorem pinj : InjOn p K := by
  intro x hx y hy he
  by_contra hn
  have f : (x-y)*(3-(x^2+x*y+y^2)) = 0 := by
    unfold p at he
    linear_combination 3*he
  have s := (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr hn)
  have eq : x^2+x*y+y^2 = 3 := by linear_combination -s
  have hx' : ‖x^2‖ ≤ 1 := by rw [norm_pow]; nlinarith [normK hx, norm_nonneg x]
  have hy' : ‖y^2‖ ≤ 1 := by rw [norm_pow]; nlinarith [normK hy, norm_nonneg y]
  have hxy : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]; simpa using mul_le_mul (normK hx) (normK hy) (norm_nonneg _) zero_le_one
  have sr := congrArg Complex.re eq
  change (x^2).re+(x*y).re+(y^2).re = 3 at sr
  have u := re_one hx' (by linarith [(x*y).re_le_norm, (y^2).re_le_norm])
  have v := re_one hxy (by linarith [(x^2).re_le_norm, (y^2).re_le_norm])
  have xy : x*(x-y) = 0 := by linear_combination u-v
  rcases mul_eq_zero.mp xy with e | e
  · simp [e] at u
  · exact hn (sub_eq_zero.mp e)

theorem lne {a w : ℂ} (ha : a ∈ D) (hw : w ∈ K) : l a w ≠ 0 := by
  intro hh
  have e : w^2+w*a+a^2 = 3 := by unfold l at hh; linear_combination -3*hh
  have q : ‖w^2+w*a+a^2‖ ≤ ‖w‖^2+‖w‖*‖a‖+‖a‖^2 := by
    have h1 := norm_add_le (w^2+w*a) (a^2)
    have h2 := norm_add_le (w^2) (w*a)
    rw [norm_pow] at h1
    rw [norm_pow, norm_mul] at h2
    linarith
  rw [e] at q
  norm_num at q
  have xy := mul_le_mul_of_nonneg_right (normK hw) (norm_nonneg a)
  nlinarith [normK hw,normD ha,norm_nonneg w,norm_nonneg a,
    mul_nonneg (sub_nonneg.mpr (normK hw)) (by positivity : 0 ≤ 1 + ‖w‖),
    mul_pos (sub_pos.mpr (normD ha)) (by positivity : 0 < 1 + ‖a‖)]

theorem dne {w : ℂ} (hw : w ∈ K) : d w ≠ 0 := by simpa [l,d] using lne zeroD hw

theorem lself (a : ℂ) : l a a = 1-a^2 := by unfold l; ring
theorem factor (w a : ℂ) : p w-p a = (w-a)*l a w := by unfold p l; ring

theorem hcont (w : ℂ) (hw : w ∈ K) : ContinuousAt h w := by
  apply (Complex.continuousAt_sqrt (z := 1-w^2) (Or.inl ?_)).comp (f := fun u : ℂ => 1-u^2)
    (show ContinuousAt (fun u : ℂ => 1-u^2) w by fun_prop)
  simp only [sub_re, one_re]
  have h1 := (w^2).re_le_norm
  rw [norm_pow] at h1
  nlinarith [normK hw,norm_nonneg w]

theorem hdiff : DifferentiableOn ℂ h D := by
  intro w hw
  apply ((Complex.differentiableAt_sqrt (z := 1-w^2) (Or.inl ?_)).comp w
    (show DifferentiableAt ℂ (fun u : ℂ => 1-u^2) w by fun_prop)).differentiableWithinAt
  simp only [sub_re, one_re]
  have h1 := (w^2).re_le_norm
  rw [norm_pow] at h1
  nlinarith [normD hw,norm_nonneg w, mul_pos (sub_pos.mpr (normD hw)) (by positivity : 0 < 1+‖w‖)]

theorem hsquare (w : ℂ) : h w ^ 2 = deriv p w := by
  rw [(pd w).deriv]
  simp [h,Complex.sqrt, ← Complex.cpow_nat_mul]

theorem bv : BoundedVariationOn (fun t : ℝ => p (circleMap 0 1 t)) (Icc 0 (2*π)) := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => p (circleMap 0 1 t)) := by
    unfold p
    have hh : ContDiff ℝ 1 (circleMap 0 1) := contDiff_circleMap _ _
    fun_prop
  obtain ⟨_,hl⟩ := hc.contDiffOn.exists_lipschitzOnWith (by decide) (convex_Icc 0 (2*π)) isCompact_Icc
  have hp : (0:ℝ) ≤ 2*π := by positivity
  simpa using hl.locallyBoundedVariationOn 0 (2*π) (left_mem_Icc.mpr hp) (right_mem_Icc.mpr hp)

theorem radial (t : ℝ) : Tendsto (fun r : ℝ => h ((r:ℂ)*circleMap 0 1 t))
    (𝓝[<] 1) (𝓝 (h (circleMap 0 1 t))) := by
  have he : circleMap 0 1 t ∈ K := by simp [K,dist_eq_norm,norm_circleMap_zero]
  have ht : Tendsto (fun r : ℝ => (r:ℂ)*circleMap 0 1 t) (𝓝[<] 1) (𝓝 (circleMap 0 1 t)) := by
    have c : ContinuousAt (fun r : ℝ => (r:ℂ)*circleMap 0 1 t) 1 := by fun_prop
    simpa using c.continuousWithinAt.tendsto (s := Iio 1)
  exact (hcont _ he).tendsto.comp ht


theorem partial_fraction {B : ℂ → ℂ} {a : ℂ} (ha : a ∈ D) (hB : DiffContOnCl ℂ B D)
    (hz : (∮ w in C(0,1), B w/(w^2*(w-a))) = 0) :
    B a = B 0 + a * deriv B 0 := by
  have hx {w : ℂ} (hw : w ∈ sphere (0:ℂ) 1) : w ≠ 0 ∧ w-a ≠ 0 := by
    have hn : ‖w‖ = 1 := by simpa [mem_sphere,dist_eq_norm] using hw
    constructor
    · rintro rfl; simp at hn
    · intro e; have := sub_eq_zero.mp e; rw [this] at hn; linarith [normD ha]
  have hc := hB.continuousOn_ball.mono sphere_subset_closedBall
  have c1 : ContinuousOn (fun w => B w/(w-a)) (sphere 0 1) :=
    hc.div (by fun_prop) (fun _ hw => (hx hw).2)
  have c2 : ContinuousOn (fun w => B w/w) (sphere 0 1) :=
    hc.div continuousOn_id (fun _ hw => (hx hw).1)
  have c3 : ContinuousOn (fun w => B w/w^2) (sphere 0 1) :=
    hc.div (by fun_prop) (fun _ hw => pow_ne_zero 2 (hx hw).1)
  have hEq : (∮ w in C(0,1), a^2*(B w/(w^2*(w-a)))) =
      ∮ w in C(0,1), (B w/(w-a)-B w/w)-a*(B w/w^2) := by
    apply circleIntegral.integral_congr zero_le_one
    intro w hw
    dsimp
    field_simp [(hx hw).1, (hx hw).2]
    ring
  have ca : (∮ w in C(0,1), B w/(w-a)) = (2*π*I)*B a := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using hB.circleIntegral_sub_inv_smul ha
  have c0 : (∮ w in C(0,1), B w/w) = (2*π*I)*B 0 := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using hB.circleIntegral_sub_inv_smul zeroD
  have cd : (∮ w in C(0,1), B w/w^2) = (2*π*I)*deriv B 0 := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using
      hB.deriv_eq_smul_circleIntegral (c := 0) (by norm_num : (0:ℝ)<1)
  have split₁ := circleIntegral.integral_sub ((c1.sub c2).circleIntegrable zero_le_one)
      (((continuousOn_const (c := a)).mul c3).circleIntegrable zero_le_one)
  have split₂ := circleIntegral.integral_sub (c1.circleIntegrable zero_le_one) (c2.circleIntegrable zero_le_one)
  simp only [Pi.sub_apply,Pi.mul_apply] at split₁ split₂
  rw [circleIntegral.integral_const_mul, hz, mul_zero, split₁, split₂,
    circleIntegral.integral_const_mul, ca,c0,cd] at hEq
  apply mul_left_cancel₀ two_pi_I_ne_zero
  linear_combination -hEq


noncomputable def F (g : ℂ → ℂ) (w : ℂ) := (1+w*g w)*h w*(1-w^2)/d w
noncomputable def B (g : ℂ → ℂ) (a w : ℂ) := F g w / l a w

theorem Freg {g : ℂ → ℂ} (gd : DifferentiableOn ℂ g D) (gc : ContinuousOn g K) :
    DiffContOnCl ℂ (F g) D := by
  apply DiffContOnCl.mk_ball
  · unfold F
    apply DifferentiableOn.div
    · have hh := hdiff
      fun_prop
    · unfold d; fun_prop
    · exact fun w hw => dne (ball_subset_closedBall hw)
  · unfold F
    apply ContinuousOn.div
    · have hh : ContinuousOn h K := fun w hw => (hcont w hw).continuousWithinAt
      fun_prop
    · unfold d; fun_prop
    · exact fun _ hw => dne hw

theorem Breg {g : ℂ → ℂ} {a : ℂ} (ha : a ∈ D) (hf : DiffContOnCl ℂ (F g) D) :
    DiffContOnCl ℂ (B g a) D := by
  apply DiffContOnCl.mk_ball
  · exact hf.1.div (by unfold l; fun_prop) (fun _ hw => lne ha (ball_subset_closedBall hw))
  · exact hf.continuousOn_ball.div (by unfold l; fun_prop) (fun _ hw => lne ha hw)

theorem Bderiv {g : ℂ → ℂ} {a : ℂ} (ha : a ∈ D) (hf : DiffContOnCl ℂ (F g) D) :
    deriv (B g a) 0 = (deriv (F g) 0*d a+a/3)/(d a)^2 := by
  have hl0 : l a 0 = d a := by simp [l,d]
  have hF0 : F g 0 = 1 := by simp [F,h,d]
  have lderiv : HasDerivAt (l a) (-a/3) 0 := by
    have idd := hasDerivAt_id (𝕜 := ℂ) (0:ℂ)
    have t := (hasDerivAt_const (0:ℂ) (1:ℂ)).sub
      ((((idd.pow 2).add (idd.mul_const a)).add_const (a^2)).div_const 3)
    convert t using 1 <;> first | rfl | (norm_num; ring)
  have hb := (hf.differentiableAt isOpen_ball zeroD).hasDerivAt.div lderiv
    (hl0 ▸ dne (ball_subset_closedBall ha) : l a 0 ≠ 0)
  change deriv (F g / l a) 0 = _
  rw [hb.deriv,hl0,hF0]
  ring

theorem ppath (t : ℝ) : deriv (fun s : ℝ => p (circleMap 0 1 s)) t =
    deriv (circleMap 0 1) t * (1-(circleMap 0 1 t)^2) := by
  simpa [deriv_circleMap,smul_eq_mul,Function.comp_def] using
    ((pd (circleMap 0 1 t)).scomp t (hasDerivAt_circleMap 0 1 t)).deriv

theorem boundary_integral {g : ℂ → ℂ} {a : ℂ} (ha : a ∈ D)
    (hz : (∫ t in (0:ℝ)..2*π,
      (1 / circleMap 0 1 t + g (circleMap 0 1 t)) * h (circleMap 0 1 t) *
        deriv (fun s : ℝ => p (circleMap 0 1 s)) t /
        (p (circleMap 0 1 t) * (p (circleMap 0 1 t)-p a))) = 0) :
    (∮ w in C(0,1), B g a w/(w^2*(w-a))) = 0 := by
  refine Eq.trans ?_ hz
  unfold circleIntegral
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [ppath,smul_eq_mul]
  let w := circleMap 0 1 t
  have wn : ‖w‖ = 1 := by simp [w,norm_circleMap_zero]
  have wk : w ∈ K := by simp [K,dist_eq_norm,wn]
  have w0 : w ≠ 0 := by intro e; rw [e,norm_zero] at wn; norm_num at wn
  have wa : w-a ≠ 0 := by intro e; rw [sub_eq_zero.mp e] at wn; linarith [normD ha]
  change deriv (circleMap 0 1) t * (B g a w / (w^2*(w-a))) =
    (1/w+g w)*h w*(deriv (circleMap 0 1) t*(1-w^2))/(p w*(p w-p a))
  rw [factor,show p w = w*d w by unfold p d; ring]
  unfold B F
  field_simp [w0,wa,lne ha wk,dne wk]


end TwoCusps
open TwoCusps

theorem OMA.solution : type_of% @OMA.S_mo_272988.main := by
  dsimp only
  intro hall
  have pc : Continuous p := by unfold p; fun_prop
  obtain ⟨g,gd,gc,hi⟩ := hall p h pc.continuousOn pinj
    (fun w _ => (pd w).differentiableAt.differentiableWithinAt) bv hdiff
    (fun w _ => hsquare w) (Filter.Eventually.of_forall radial)
    1 (fun _ => 0) Polynomial.X 1 (fun _ => zeroD)
    (by simp) (by norm_num)
  have hf := Freg gd gc
  have eq : EqOn (fun a => (1+a*g a)*h a*d a)
      (fun a => 1+a*deriv (F g) 0*d a) D := by
    intro a ha
    have hz := (hi (p a) ⟨a,ha,rfl⟩).2
    simp only [Polynomial.eval_one, Polynomial.eval_X, Fin.prod_univ_one,
      show p 0 = 0 by simp [p], sub_zero] at hz
    have hh := partial_fraction ha (Breg ha hf) (boundary_integral ha hz)
    have da := dne (ball_subset_closedBall ha)
    have la : 1-a^2 ≠ 0 := lself a ▸ lne ha (ball_subset_closedBall ha)
    rw [Bderiv ha hf] at hh
    unfold B at hh
    rw [lself, show l a 0 = d a by simp [l,d],
      show F g 0 = 1 by simp [F,h,d] ] at hh
    unfold F at hh
    field_simp [la,da] at hh
    dsimp only
    unfold F
    unfold d at hh ⊢
    linear_combination hh/3
  have hc1 : ContinuousOn (fun a => (1+a*g a)*h a*d a) K := by
    have hgc : ContinuousOn g K := gc
    have hh : ContinuousOn h K := fun w hw => (hcont w hw).continuousWithinAt
    unfold d
    fun_prop
  have hc2 : ContinuousOn (fun a => 1+a*deriv (F g) 0*d a) K := by unfold d; fun_prop
  have he := eq.of_subset_closure hc1 hc2 ball_subset_closedBall (by simp [D,K,closure_ball])
  have e1 := he (show (1:ℂ) ∈ K by simp [K,dist_eq_norm])
  have e2 := he (show (-1:ℂ) ∈ K by simp [K,dist_eq_norm])
  norm_num [h,d] at e1 e2
  have ez : (0:ℂ) = 2 := by linear_combination e1+e2
  norm_num at ez
