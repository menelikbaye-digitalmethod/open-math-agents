import OMAStatements.S_arxiv_1901_09258
import Mathlib

open Real Set OMA.S_arxiv_1901_09258
namespace BoundaryRatio

private def geom (k : ℕ) (t : ℝ) := ∑ j ∈ Finset.range k, t^j

private theorem gap (m : ℕ) {x : ℝ} (hx : 0 < x) (h : x < 1) :
    (m+2:ℝ)*x^(m+1)*(1-x^2) < 1-(x^(m+2))^2 := by
  induction m with
  | zero =>
    norm_num
    nlinarith [mul_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr h)) (show 0 < 1-x^2 by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+x by positivity)])]
  | succ m ih =>
    have factor := mul_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr (pow_lt_one₀ hx.le h (by omega : m+2 ≠ 0))))
      (sub_pos.mpr (pow_lt_one₀ hx.le h (by omega : m+3 ≠ 0)))
    push_cast
    simp only [pow_succ] at factor ih ⊢
    nlinarith [mul_lt_mul_of_pos_left ih hx]

private theorem square_gap (m : ℕ) {x : ℝ} (hx : 0 < x) (h : x < 1) :
    ((m+2:ℝ)^2 * x^(m+1))*(1-x)^2 ≤ (1-x^(m+2))^2 := by
  let s := sqrt x
  have hs : 0 < s := sqrt_pos.mpr hx
  have hs' : s < 1 := by dsimp [s]; exact (sqrt_lt' (by norm_num)).mpr (by simpa using h)
  have hsq : s^2 = x := sq_sqrt hx.le
  have h₁ := gap m hs hs'
  rw [hsq,← pow_mul, Nat.mul_comm (m+2) 2,pow_mul,hsq] at h₁
  have hL : 0 ≤ (m+2:ℝ)*s^(m+1)*(1-x) := by positivity
  have h₂ := mul_self_le_mul_self hL h₁.le
  have hp : (s^(m+1))^2 = x^(m+1) := by rw [← pow_mul, Nat.mul_comm,pow_mul,hsq]
  nlinarith [show ((m+2:ℝ)*s^(m+1)*(1-x))^2 = ((m+2:ℝ)^2*x^(m+1))*(1-x)^2 by rw [← hp]; ring]

private noncomputable def num (m : ℕ) (x : ℝ) := (x-x^(m+2))/(1-x^(m+3))
private noncomputable def logPart (m : ℕ) (x : ℝ) :=
  log (1-x) + (m+1:ℝ)*log (1-x^(m+3)) - (m+2:ℝ)*log (1-x^(m+2))

private theorem shapes (m : ℕ) :
    StrictMonoOn (num m) (Ioo 0 1) ∧ AntitoneOn (logPart m) (Ioo 0 1) := by
  have powers (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (j : ℕ) (hj : j ≠ 0) :
      0 < 1-x^j := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 hj)
  have pd (x : ℝ) (j : ℕ) : HasDerivAt (fun t : ℝ => t^(j+1)) ((j+1:ℝ)*x^j) x := by
    simpa using hasDerivAt_pow (j+1) x
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      exact (powers x hx _ (by omega)).ne'
    intro x hx
    rw [isOpen_Ioo.interior_eq] at hx
    have hD := ((hasDerivAt_id x).sub (pd x (m+1))).div
      ((hasDerivAt_const x (1:ℝ)).sub (pd x (m+2))) (powers x hx _ (by omega)).ne'
    change 0 < deriv (fun t : ℝ => (t-t^(m+2))/(1-t^(m+3))) x
    rw [show deriv (fun t : ℝ => (t-t^(m+2))/(1-t^(m+3))) x = _ from hD.deriv]
    apply div_pos _ (sq_pos_of_pos (powers x hx _ (by omega)))
    have H := gap m hx.1 hx.2
    simp only [id_eq,Pi.sub_apply,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ] at H ⊢
    nlinarith
  · apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · unfold logPart
      fun_prop (disch := intros; first | positivity | exact (powers _ ‹_› _ (by omega)).ne' | exact (sub_pos.mpr (show _ < _ from (‹_ ∈ Ioo _ _›).2)).ne')
    all_goals
      intro x hx
      rw [isOpen_Ioo.interior_eq] at hx
    all_goals
      have hl := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log (sub_pos.mpr hx.2).ne'
      have hp (j : ℕ) := ((hasDerivAt_const x (1:ℝ)).sub (pd x j)).log (powers x hx (j+1) (by omega)).ne'
      have hD := (hl.add ((hp (m+2)).const_mul (m+1:ℝ))).sub ((hp (m+1)).const_mul (m+2:ℝ))
      try exact hD.differentiableAt.differentiableWithinAt
    change deriv (fun t : ℝ => log (1-t)+(m+1:ℝ)*log (1-t^(m+3))-(m+2:ℝ)*log (1-t^(m+2))) x ≤ 0
    rw [show deriv (fun t : ℝ => log (1-t)+(m+1:ℝ)*log (1-t^(m+3))-(m+2:ℝ)*log (1-t^(m+2))) x = _ from hD.deriv]
    simp only [Pi.sub_apply,id_eq,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,zero_sub]
    have H := square_gap m hx.1 hx.2
    have h1 := sub_pos.mpr hx.2
    have h2 := powers x hx (m+2) (by omega)
    have h3 := powers x hx (m+3) (by omega)
    field_simp [h1.ne',h2.ne',h3.ne',h1,h2,h3]
    simp only [pow_succ] at H ⊢
    nlinarith

private theorem gpos (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < geom (j+1) t := by
  induction j with
  | zero => simp [geom]
  | succ j ih =>
    unfold geom at *
    rw [Finset.sum_range_succ]
    positivity

private noncomputable def factor (m : ℕ) (t : ℝ) :=
  geom (m+3) t ^ (m+1) / geom (m+2) t ^ (m+2)

private noncomputable def curve (m : ℕ) (a t : ℝ) :=
  t * geom (m+1) t / geom (m+3) t - factor m t / a^(m+2)

private theorem continuous_curve (m : ℕ) (a : ℝ) :
    ContinuousOn (curve m a) (Icc 0 1) := by
  have cg (j : ℕ) : Continuous (geom j) := by unfold geom; fun_prop
  unfold curve factor
  exact ((continuousOn_id.mul (cg _).continuousOn).div (cg _).continuousOn
    (fun x hx => (gpos _ hx.1).ne')).sub
      ((((cg _).continuousOn.pow _).div ((cg _).continuousOn.pow _)
        (fun x hx => (pow_pos (gpos _ hx.1) _).ne')).div_const _)

private theorem increasing (m : ℕ) {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (curve m a) (Ioo 0 1) := by
  have form (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (j : ℕ) :
      geom j t = (1-t^j)/(1-t) :=
    (eq_div_iff (sub_pos.mpr ht.2).ne').2 (geom_sum_mul_of_le_one ht.2.le j)
  have g (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      t * geom (m+1) t / geom (m+3) t = num m t := by
    rw [form _ ht,form _ ht]
    unfold num
    field_simp [sub_ne_zero.mpr ht.2.ne',sub_ne_zero.mpr (pow_lt_one₀ ht.1.le ht.2 (by omega : m+3 ≠ 0)).ne']
    ring
  have lg (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : log (factor m t) = logPart m t := by
    have hn (j : ℕ) : 1-t^(j+1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by omega))).ne'
    have pos (j : ℕ) := gpos j ht.1.le
    unfold factor logPart
    rw [log_div (pow_pos (pos _) _).ne' (pow_pos (pos _) _).ne',log_pow,log_pow,
      form _ ht,form _ ht,log_div (hn _) (sub_pos.mpr ht.2).ne',
      log_div (hn _) (sub_pos.mpr ht.2).ne']
    push_cast
    ring
  intro x hx y hy hxy
  have positive (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < factor m t := by
    unfold factor; exact div_pos (pow_pos (gpos _ ht.1.le) _) (pow_pos (gpos _ ht.1.le) _)
  have hf : factor m y ≤ factor m x := by
    apply (log_le_log_iff (positive _ hy) (positive _ hx)).mp
    rw [lg _ hy,lg _ hx]
    exact (shapes m).2 hx hy hxy.le
  unfold curve
  rw [g _ hx,g _ hy]
  linarith [(shapes m).1 hx hy hxy, div_le_div_of_nonneg_right hf (pow_pos ha (m+2)).le]

private theorem before_end (m : ℕ) {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (0:ℝ) 1) :
    curve m a x < curve m a 1 := by
  let y := (x+1)/2
  have hxy : x < y := by dsimp [y]; linarith [hx.2]
  have hy : y ∈ Ioo (0:ℝ) 1 := ⟨lt_trans hx.1 hxy,by dsimp [y]; linarith [hx.2]⟩
  apply lt_of_lt_of_le (increasing m ha hx hy hxy)
  have hcl : (1:ℝ) ∈ closure (Ioo y 1) := by rw [closure_Ioo hy.2.ne]; exact ⟨hy.2.le,le_rfl⟩
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hcont := (continuous_curve m a 1 (show (1:ℝ) ∈ Icc 0 1 by simp)).mono
    (show Ioo y 1 ⊆ Icc 0 1 from fun t ht => ⟨(hy.1.trans ht.1).le,ht.2.le⟩)
  apply ge_of_tendsto hcont
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ((increasing m ha) hy ⟨hy.1.trans ht.1,ht.2⟩ ht.1).le

-- Solve (4.28) as a two-by-two linear system in a and aθ.
private theorem identify {a b c d u v X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (hlt : Y < X)
    (h₁ : (1+X)*a+Y*b = u*(1+X+Y)) (h₂ : (1+Y)*a+X*b = v*(1+X+Y))
    (h₃ : (1+X)*c+Y*d = u*(1+X+Y)) (h₄ : (1+Y)*c+X*d = v*(1+X+Y)) :
    a = c ∧ b = d := by
  have det : (X-Y)*(1+X+Y) ≠ 0 := (mul_pos (sub_pos.mpr hlt) (by positivity)).ne'
  have eq : a = c := by
    apply mul_left_cancel₀ det
    linear_combination X*(h₁-h₃)-Y*(h₂-h₄)
  refine ⟨eq,?_⟩
  apply mul_left_cancel₀ hY.ne'
  rw [eq] at h₁
  linarith

private theorem reduced (m : ℕ) {a θ u t : ℝ} (hu : 0 < u) (ht : t ∈ Ioo (0:ℝ) 1) :
    asymmetric (m+2) a θ (u,t) ↔
      u * geom (m+3) t = a * geom (m+2) t ∧
      a*θ*geom (m+2) t = u*t*geom (m+1) t - 1/u^(m+1) := by
  let J := geom (m+1) t
  let G := geom (m+2) t
  let H := geom (m+3) t
  let C := u*H/G
  let D := (u*t*J - 1/u^(m+1))/G
  have hG : G ≠ 0 := (gpos (m+1) ht.1.le).ne'
  have oneMore (j : ℕ) : geom (j+1) t = 1+t*geom j t := by
    simp [geom,Finset.sum_range_succ',pow_succ',Finset.mul_sum,add_comm]
  have hgj : G = 1+t*J := oneMore _
  have hhg : H = 1+t*G := oneMore _
  have htj : t^(m+1) = 1-(1-t)*J := by
    have hh := geom_sum_mul_of_le_one ht.2.le (m+1)
    change J*(1-t) = _ at hh
    linarith
  have sys : (1+u^(m+2))*C+(u*t)^(m+2)*D = u*(1+u^(m+2)+(u*t)^(m+2)) ∧
      (1+(u*t)^(m+2))*C+u^(m+2)*D = (u*t)*(1+u^(m+2)+(u*t)^(m+2)) := by
    dsimp only [C,D]
    constructor <;>
      simp only [mul_pow,pow_succ u (m+1),pow_succ t (m+1),htj] <;>
      field_simp [hG,(pow_pos hu (m+1)).ne'] <;> rw [hhg,hgj] <;> ring
  constructor
  · rintro ⟨_,_,_,h₁,h₂⟩
    obtain ⟨eq₁,eq₂⟩ := identify (pow_pos hu _) (pow_pos (mul_pos hu ht.1) _)
      (pow_lt_pow_left₀ (show u*t < u by nlinarith [mul_pos hu (sub_pos.mpr ht.2)]) (mul_pos hu ht.1).le (by omega)) h₁ h₂ sys.1 sys.2
    exact ⟨((eq_div_iff hG).mp eq₁).symm,(eq_div_iff hG).mp eq₂⟩
  · rintro ⟨he₁,he₂⟩
    have hC : a = C := (eq_div_iff hG).mpr he₁.symm
    have hD : a*θ = D := (eq_div_iff hG).mpr he₂
    rw [← hD,← hC] at sys
    exact ⟨hu,ht.1,ht.2,sys.1,sys.2⟩

private theorem fits (m : ℕ) {a θ u t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (0:ℝ) 1) :
    asymmetric (m+2) a θ (u,t) ↔
      u = a*geom (m+2) t / geom (m+3) t ∧ θ = curve m a t := by
  let U := a*geom (m+2) t / geom (m+3) t
  have hg1 := gpos (m+1) ht.1.le
  have hg2 := gpos (m+2) ht.1.le
  have hu : 0 < U := div_pos (mul_pos ha hg1) hg2
  have formula : (U*t*geom (m+1) t - 1/U^(m+1))/(a*geom (m+2) t) = curve m a t := by
    dsimp [U,curve,factor]
    rw [div_pow,mul_pow]
    field_simp [hg1.ne',hg2.ne',ha.ne']
    ring
  rw [← formula]
  constructor
  · intro hz
    obtain ⟨hh,hθ⟩ := (reduced m hz.1 ht).mp hz
    have eq : u = U := (eq_div_iff hg2.ne').mpr hh
    refine ⟨eq,(eq_div_iff (mul_pos ha hg1).ne').mpr ?_⟩
    rw [← eq]; linarith
  · rintro ⟨rfl,hθ⟩
    apply (reduced m hu ht).mpr
    refine ⟨(eq_div_iff hg2.ne').mp rfl,?_⟩
    have HH := (eq_div_iff (mul_pos ha hg1).ne').mp hθ
    linarith

private theorem at_zero (m : ℕ) (a : ℝ) (ha : 0 < a) : curve m a 0 < 0 := by
  simp [curve,factor,geom,ha,Finset.sum_range_succ',pow_succ]

private theorem critical (m : ℕ) {a θ : ℝ} (ha : 0 < a) :
    θ < curve m a 1 ↔ (m+3:ℝ)^(m+2) < a^(m+2)*(m+2:ℝ)^(m+2)*((m+1:ℝ)-(m+3:ℝ)*θ) := by
  simp only [curve,factor,geom,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one,one_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have h2 : 0 < (m+2:ℝ) := by positivity
  have h3 : 0 < (m+3:ℝ) := by positivity
  field_simp [ha,h2,h3]
  ring_nf
  constructor <;> intro h <;> linarith

end BoundaryRatio
open BoundaryRatio

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_09258.main := by
  intro k h4 a θ ha hθ _
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  push_cast
  have crit : θ < curve m a 1 ↔ ((m:ℝ) + 2 + 1)^(m+2) <
      a^(m+2) * ((m:ℝ)+2)^(m+2)*((m:ℝ)+2-1-((m:ℝ)+2+1)*θ) := by
    convert critical m (θ := θ) ha using 1 <;> ring_nf
  split_ifs with hc
  · have hend := crit.mpr hc
    have hstart := (at_zero m a ha).trans hθ
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
      (continuous_curve m a) (show θ ∈ Icc (curve m a 0) (curve m a 1) from ⟨hstart.le,hend.le⟩)
    have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (by rintro rfl; linarith),
      lt_of_le_of_ne ht.2 (by rintro rfl; linarith)⟩
    refine ⟨(_,t),(fits m ha ht').mpr ⟨rfl,he.symm⟩,?_⟩
    rintro ⟨v,s⟩ hs
    have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨hs.2.1,hs.2.2.1⟩
    obtain ⟨hv,hsθ⟩ := (fits m ha hs').mp hs
    have hst := (increasing m ha).injOn hs' ht' (hsθ.symm.trans he.symm)
    subst s
    exact Prod.ext hv rfl
  · rintro ⟨⟨u,t⟩,hz⟩
    have ht : t ∈ Ioo (0:ℝ) 1 := ⟨hz.2.1,hz.2.2.1⟩
    have hθt := ((fits m ha ht).mp hz).2
    exact hc (crit.mp (hθt ▸ before_end m ha ht))
