import OMAStatements.S_mo_484988
import Mathlib

open Real MeasureTheory Set
noncomputable section
private lemma primitive (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..t, f s) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private lemma antipodal (T : ℝ) (hT : 0 ≤ T) (q D v : ℝ → ℝ) (dq : ∀ s, HasDerivAt q (D s) s)
    (q0 : q 0 = 1) (qT : q T = -1) (hq : ∀ s, (q s)^2 ≤ 1)
    (hv : Continuous v) (nv : ∀ s, 0 ≤ v s)
    (h : ∀ s, (D s)^2 ≤ (1-(q s)^2)*(v s)^2) : π ≤ ∫ s in (0:ℝ)..T, v s := by
  let I := ∫ s in (0:ℝ)..T, v s
  have bound (r : ℝ) (hr : r ∈ Ioo 0 1) : arccos (-r) - arccos r ≤ I := by
    let F (s : ℝ) := arccos (r*q s) - ∫ t in (0:ℝ)..s, v t
    have dF (s : ℝ) : HasDerivAt F ((-(1/sqrt (1-(r*q s)^2)))*(r*D s)-v s) s := by
      have ht : (r*q s)^2 < 1 := by rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr (hq s)),hr.1,hr.2,mul_pos (sub_pos.mpr hr.2) (show 0<1+r by linarith [hr.1])]
      exact ((hasDerivAt_arccos (by intro e;rw [e] at ht;norm_num at ht) (by intro e;rw [e] at ht;norm_num at ht)).comp s ((dq s).const_mul r)).sub (primitive v hv s)
    have monoF : Antitone F := antitone_of_deriv_nonpos (fun s => (dF s).differentiableAt) (by
      intro s; rw [(dF s).deriv]; have rr : r^2<1 := by nlinarith [mul_pos (sub_pos.mpr hr.2) (show 0<1+r by linarith [hr.1])]
      have pos : 0 < 1-(r*q s)^2 := by rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr (hq s))]
      have sqv := Real.sq_sqrt pos.le
      have sqle : (-r*D s)^2 ≤ (v s*sqrt (1-(r*q s)^2))^2 := by
        calc _ = r^2*(D s)^2 := by ring
             _ ≤ r^2*((1-(q s)^2)*(v s)^2) := mul_le_mul_of_nonneg_left (h s) (sq_nonneg _)
             _ ≤ _ := by rw [mul_pow,sqv];nlinarith [mul_nonneg (sub_nonneg.mpr rr.le) (sq_nonneg (v s))]
      have le : -r*D s ≤ v s*sqrt (1-(r*q s)^2) := (le_abs_self _).trans (abs_le_of_sq_le_sq sqle (mul_nonneg (nv s) (sqrt_nonneg _)))
      have hp := sqrt_pos.2 pos; have le' := (div_le_iff₀ hp).2 le
      apply sub_nonpos.mpr
      calc _ = (-r * D s) / sqrt (1-(r*q s)^2) := by ring
           _ ≤ _ := le')
    have hx := monoF hT; simp [F,qT,q0,I] at hx ⊢;linarith
  have hc : IsClosed {r : ℝ | arccos (-r) - arccos r ≤ I} := isClosed_le (by fun_prop) continuous_const
  have hh := closure_minimal (show Ioo (0:ℝ) 1 ⊆ {r | arccos (-r) - arccos r ≤ I} from fun r hr => bound r hr) hc
  have he : (1:ℝ) ∈ closure (Ioo 0 1) := by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]; constructor <;> norm_num
  simpa [I] using hh he

private lemma triple (a b c x y z : ℝ) : (a*x+b*y+c*z)^2 ≤ (a^2+b^2+c^2)*(x^2+y^2+z^2) := by
  nlinarith only [sq_nonneg (a*y-b*x),sq_nonneg (a*z-c*x),sq_nonneg (b*z-c*y)]

private lemma liftBound (A B t u w d e f : ℝ) (hn : A^2+B^2=1) :
    let q := A*cos t*cos u+B*sin t*cos w
    let D := (-A*sin t*cos u+B*cos t*cos w)*d + (-A*sin u)*(cos t*e) + (-B*sin w)*(sin t*f)
    q^2 ≤ 1 ∧ D^2 ≤ (1-q^2)*(d^2 + (cos t*e)^2 + (sin t*f)^2) := by
  dsimp only
  let b := -A*sin t*cos u+B*cos t*cos w
  have id : (A*cos t*cos u+B*sin t*cos w)^2 + (b^2 + (-A*sin u)^2 + (-B*sin w)^2) = 1 := by
    dsimp [b]; have := sin_sq_add_cos_sq t;have := sin_sq_add_cos_sq u;have := sin_sq_add_cos_sq w;grobner
  have he : b^2 + (-A*sin u)^2 + (-B*sin w)^2 = 1 - (A*cos t*cos u+B*sin t*cos w)^2 := by linarith
  constructor
  · nlinarith only [id,sq_nonneg b,sq_nonneg (-A*sin u),sq_nonneg (-B*sin w)]
  · rw [←he];exact triple b _ _ _ _ _

private lemma speed (t g d u : ℝ) :
    (d/2)^2 + (cos t*((cos (2*t)-g)/2-1/2))^2 + (sin t*((cos (2*t)-g)/2+1/2))^2 =
      (sin (2*t)^2+d^2+g^2)/4 := by
  rw [cos_two_mul,sin_two_mul];have := sin_sq_add_cos_sq t;grobner

theorem OMA.solution : type_of% @OMA.S_mo_484988.main := by
  intro θ hθ per
  let T : ℝ := 2*π
  let v (s : ℝ) := sqrt (sin (θ s)^2 + (deriv θ s)^2)
  let C := ∫ s in (0:ℝ)..T, cos (θ s)
  let L := ∫ s in (0:ℝ)..T, v s
  have t0 : 0 < T := by dsimp [T];positivity
  have dθ (s : ℝ) := (hθ.differentiable (by norm_num)).differentiableAt (x:=s) |>.hasDerivAt
  have cv : Continuous v := Real.continuous_sqrt.comp (((continuous_sin.comp hθ.continuous).pow 2).add (hθ.continuous_deriv_one.pow 2))
  have nv (s : ℝ) : 0 ≤ v s := sqrt_nonneg _
  have cl : 0 ≤ L := intervalIntegral.integral_nonneg t0.le (fun s _ => nv s)
  change 4*π^2 ≤ C^2+L^2
  have bound (δ : ℝ) (hδ : 0<δ) : 4*π^2 ≤ C^2+(L+δ*T)^2 := by
    let W (s : ℝ) := v s + δ
    let H := L+δ*T
    have hp : 0<H := by dsimp [H];positivity
    let k := C/H
    let b (s : ℝ) := (cos (θ s)-k*W s)/2
    let φ (x : ℝ) := ∫ t in (0:ℝ)..x,b t
    let f (s : ℝ) := θ s / 2
    let u (s : ℝ) := φ s - s/2
    let w (s : ℝ) := φ s + s/2
    let A := cos (f 0); let B := sin (f 0)
    let q (s : ℝ) := A*cos (f s)*cos (u s)+B*sin (f s)*cos (w s)
    let D (s : ℝ) := (-A*sin (f s)*cos (u s)+B*cos (f s)*cos (w s))*(deriv θ s/2) + (-A*sin (u s))*(cos (f s)*(b s-1/2)) + (-B*sin (w s))*(sin (f s)*(b s+1/2))
    let V (s : ℝ) := (sqrt (1+k^2)/2)*W s
    have cW : Continuous W := cv.add continuous_const
    have cb : Continuous b := ((continuous_cos.comp hθ.continuous).sub (cW.const_mul k)).div_const _
    have iw : (∫ t in (0:ℝ)..T,W t) = H := by dsimp only [W,H];rw [intervalIntegral.integral_add (cv.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)];simp [L,mul_comm]
    have φT : φ T = 0 := by
      dsimp only [φ,b]; rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (f:=fun s => cos (θ s)) (g:=fun s => k*W s) ((continuous_cos.comp hθ.continuous).intervalIntegrable ..) ((cW.const_mul k).intervalIntegrable ..),intervalIntegral.integral_const_mul,iw]; change (C-k*H)/2=0; simp [k,ne_of_gt hp]
    have ab : A^2+B^2=1 := by dsimp [A,B];exact cos_sq_add_sin_sq _
    have θT : θ T = θ 0 := by simpa [T] using per 0
    have dq (s : ℝ) : HasDerivAt q (D s) s := by
      have dφ := primitive b cb s
      have df := (dθ s).div_const 2
      have du := dφ.sub ((hasDerivAt_id s).div_const 2)
      have dw := dφ.add ((hasDerivAt_id s).div_const 2)
      have df' : HasDerivAt f (deriv θ s/2) s := df
      have du' : HasDerivAt u (b s-1/2) s := du
      have dw' : HasDerivAt w (b s+1/2) s := dw
      apply (((df'.cos.const_mul A).mul du'.cos).add ((df'.sin.const_mul B).mul dw'.cos)).congr_deriv
      dsimp only [D];ring
    have q0 : q 0 = 1 := by simpa [q,u,w,φ,A,B,pow_two] using ab
    have qT : q T = -1 := by
      have ht : T/2=π := by dsimp [T];ring
      have hf : f T = f 0 := by dsimp [f];rw [θT]
      simp [q,u,w,hf,φT,ht,A,B]; dsimp [A,B] at ab; nlinarith only [ab]
    have data (s : ℝ) := liftBound A B (f s) (u s) (w s) (deriv θ s/2) (b s-1/2) (b s+1/2) ab
    have ss (s : ℝ) : (deriv θ s/2)^2+(cos (f s)*(b s-1/2))^2+(sin (f s)*(b s+1/2))^2 ≤ (V s)^2 := by
      have e := speed (f s) (k*W s) (deriv θ s) 0
      have ef : 2*f s = θ s := by dsimp [f];ring
      rw [ef] at e;dsimp only [b];rw [e];have ev : (v s)^2 = _ := Real.sq_sqrt (show 0 ≤ sin (θ s)^2+(deriv θ s)^2 by positivity)
      have es := Real.sq_sqrt (show 0 ≤ 1+k^2 by positivity);dsimp only [V];rw [←ev];have z1 := congrArg (fun x : ℝ => x*(W s)^2) es; dsimp only [W] at z1 ⊢; nlinarith only [mul_nonneg hδ.le (show 0≤2*v s+δ by linarith [nv s]), z1]
    have nV (s : ℝ) : 0≤V s := by exact mul_nonneg (by positivity) (add_nonneg (nv s) hδ.le)
    have final := antipodal T t0.le q D V dq q0 qT (fun s => (data s).1) (cW.const_mul _) nV (fun s => (data s).2.trans (mul_le_mul_of_nonneg_left (ss s) (sub_nonneg.mpr (data s).1)))
    dsimp only [V] at final;rw [intervalIntegral.integral_const_mul,iw] at final
    have es := Real.sq_sqrt (show 0 ≤ 1+k^2 by positivity)
    have eK : k*H=C := by dsimp [k];field_simp
    have hh := sq_le_sq' (show -(sqrt (1+k^2)/2*H) ≤ π by nlinarith [pi_pos,mul_nonneg (sqrt_nonneg (1+k^2)) hp.le]) final
    change 4*π^2 ≤ C^2+H^2;rw [←eK];nlinarith only [hh, congrArg (fun x:ℝ=>x*H^2) es]
  have closed : IsClosed {δ : ℝ | 4*π^2 ≤ C^2+(L+δ*T)^2} := isClosed_le continuous_const (by fun_prop)
  have h := closure_minimal (show Ioi (0:ℝ) ⊆ {δ : ℝ | 4*π^2 ≤ C^2+(L+δ*T)^2} from fun x hx => bound x hx) closed
  have he : (0:ℝ) ∈ closure (Ioi (0:ℝ)) := by simp
  simpa using h he
