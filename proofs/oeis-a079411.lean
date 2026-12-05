import OMAStatements.S_oeis_a079411
import Mathlib

-- RootDisk
section
namespace OMA.A079411

open Metric

theorem exists_zero_in_disk {D D₁ D₂ : ℂ → ℂ} {z₀ : ℂ} {r M : ℝ}
    (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hD : ∀ z ∈ closedBall z₀ r, HasDerivAt D (D₁ z) z)
    (hD₁ : ∀ z ∈ closedBall z₀ r, HasDerivAt D₁ (D₂ z) z)
    (hD₂ : ∀ z ∈ closedBall z₀ r, ‖D₂ z‖ ≤ M)
    (h₁ : D₁ z₀ ≠ 0) (hcurv : M * r ≤ ‖D₁ z₀‖ / 2)
    (hres : ‖D z₀ / D₁ z₀‖ ≤ r / 2) :
    ∃ z ∈ closedBall z₀ r, D z = 0 := by
  let T (z : ℂ) := z - D z / D₁ z₀
  let K : NNReal := 1/2
  have hc : z₀ ∈ closedBall z₀ r := mem_closedBall_self hr
  have hbound (z : ℂ) (hz : z ∈ closedBall z₀ r) : ‖1 - D₁ z / D₁ z₀‖ ≤ (K : ℝ) := by
    have hm := (convex_closedBall z₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hD₁ z hz).hasDerivWithinAt) hD₂ hc hz
    have hz' : ‖z-z₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
    have he : 1 - D₁ z / D₁ z₀ = (D₁ z₀ - D₁ z) / D₁ z₀ := by field_simp
    rw [he, norm_div, norm_sub_rev]
    change ‖D₁ z - D₁ z₀‖ / ‖D₁ z₀‖ ≤ 1/2
    apply (div_le_iff₀ (norm_pos_iff.mpr h₁)).mpr
    linarith [hm.trans (mul_le_mul_of_nonneg_left hz' hM)]
  have hLip : LipschitzOnWith K T (closedBall z₀ r) :=
    (convex_closedBall z₀ r).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun z hz => ((hasDerivAt_id z).sub ((hD z hz).div_const (D₁ z₀))).hasDerivWithinAt)
      (fun z hz => hbound z hz)
  have hself : Set.MapsTo T (closedBall z₀ r) (closedBall z₀ r) := by
    intro z hz
    have hT : dist (T z₀) z₀ ≤ r/2 := by simpa [T, dist_eq_norm] using hres
    have hz' := mem_closedBall.mp hz
    have hL := hLip.dist_le_mul z hz z₀ hc
    change dist (T z) (T z₀) ≤ (1/2:ℝ) * dist z z₀ at hL
    exact mem_closedBall.mpr ((dist_triangle (T z) (T z₀) z₀).trans (by linarith))
  have hcontract : ContractingWith K (hself.restrict T _ _) := by
    refine ⟨by norm_num [K], LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    exact hLip.dist_le_mul x x.property y y.property
  obtain ⟨z, hz, hfix, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hself hcontract hc (edist_ne_top _ _)
  refine ⟨z, hz, ?_⟩
  change z - D z / D₁ z₀ = z at hfix
  exact (div_eq_zero_iff.mp (by linear_combination -hfix : D z / D₁ z₀ = 0)).resolve_right h₁

noncomputable def phase (u : ℝ) (z : ℂ) : ℂ := Complex.exp ((u : ℂ) * z)

private theorem phase_deriv (u : ℝ) (z : ℂ) :
    HasDerivAt (phase u) (phase u z * u) z := by
  unfold phase
  simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul (u : ℂ)).cexp

private theorem phase_bound {u : ℝ} {z : ℂ} (hu : u ≤ 0) (hz : 0 ≤ z.re) :
    ‖phase u z‖ ≤ 1 := by
  rw [phase, Complex.norm_exp, Real.exp_le_one_iff]
  simpa [Complex.mul_re] using mul_nonpos_of_nonpos_of_nonneg hu hz

noncomputable def characteristic (a : ℝ) (z : ℂ) : ℂ :=
  1 + a * phase (-Real.log 2) z + phase (Real.log (a/2)) z

noncomputable def characteristicD (a : ℝ) (z : ℂ) : ℂ :=
  a * (phase (-Real.log 2) z * (-Real.log 2 : ℝ)) +
    phase (Real.log (a/2)) z * Real.log (a/2)

private noncomputable def characteristicDD (a : ℝ) (z : ℂ) : ℂ :=
  a * ((phase (-Real.log 2) z * (-Real.log 2 : ℝ)) * (-Real.log 2 : ℝ)) +
    (phase (Real.log (a/2)) z * Real.log (a/2)) * Real.log (a/2)

private theorem characteristic_deriv (a : ℝ) (z : ℂ) :
    HasDerivAt (characteristic a) (characteristicD a z) z := by
  unfold characteristic characteristicD
  exact
    (((phase_deriv (-Real.log 2) z).const_mul (a : ℂ)).const_add 1).add (phase_deriv _ z)

private theorem characteristicD_deriv (a : ℝ) (z : ℂ) :
    HasDerivAt (characteristicD a) (characteristicDD a z) z := by
  unfold characteristicD characteristicDD
  exact
    ((((phase_deriv (-Real.log 2) z).mul_const ((-Real.log 2 : ℝ) : ℂ)).const_mul (a : ℂ)).add
      ((phase_deriv (Real.log (a/2)) z).mul_const ((Real.log (a/2) : ℝ) : ℂ)))

private theorem characteristicDD_bound {a : ℝ} {z : ℂ} (ha : 1/2 ≤ a) (ha' : a ≤ 1)
    (hz : 0 ≤ z.re) : ‖characteristicDD a z‖ ≤ 10 := by
  have han : 0 ≤ a := by linarith
  have hu : -Real.log 2 ≤ 0 := neg_nonpos.mpr (Real.log_nonneg (by norm_num))
  have huv : |(-Real.log 2)| ≤ 1 := by
    rw [abs_of_nonpos hu, neg_neg]; linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have hav : 0 < a/2 := by linarith
  have hv : Real.log (a/2) ≤ 0 := Real.log_nonpos hav.le (by linarith)
  have hvv : |Real.log (a/2)| ≤ 3 := by
    rw [abs_of_nonpos hv]
    have hh : (a/2)⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ hav).mpr (by linarith)
    linarith [Real.one_sub_inv_le_log_of_pos hav]
  unfold characteristicDD
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg han]
  calc
    a * (‖phase (-Real.log 2) z‖ * |-Real.log 2| * |-Real.log 2|) +
      ‖phase (Real.log (a/2)) z‖ * |Real.log (a/2)| * |Real.log (a/2)|
        ≤ 1 * ((1 * 1) * 1) + (1 * 3) * 3 := by
      gcongr <;> first | exact ha' | exact huv | exact hvv | exact phase_bound hu hz | exact phase_bound hv hz
    _ = 10 := by norm_num

noncomputable def center : ℂ := ⟨6322485/10000000, 4069473/100000⟩

theorem characteristic_root_of_disk_bounds {a : ℝ} {w : ℂ} {r : ℝ}
    (ha : 1/2 ≤ a) (ha' : a ≤ 1) (hr : 0 ≤ r) (hw : r ≤ w.re)
    (hp : 0 < (characteristicD a w).re) (hc : 10*r ≤ (characteristicD a w).re/2)
    (he : ‖characteristic a w / characteristicD a w‖ ≤ r/2) :
    ∃ z : ℂ, characteristic a z = 0 ∧ ‖z-w‖ ≤ r ∧ w.re-r ≤ z.re := by
  have hs := Complex.re_le_norm (characteristicD a w)
  have hne := norm_pos_iff.mp (hp.trans_le hs)
  have realLower (z : ℂ) (hz : z ∈ closedBall w r) : w.re-r ≤ z.re := by
    have hd : ‖z-w‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
    have h := neg_le_of_abs_le ((Complex.abs_re_le_norm (z-w)).trans hd)
    change -r ≤ z.re-w.re at h
    linarith
  obtain ⟨z,hz,h⟩ := exists_zero_in_disk (D := characteristic a)
    (D₁ := characteristicD a) (D₂ := characteristicDD a) (z₀ := w) (r := r) (M := 10)
    hr (by norm_num) (fun z _ => characteristic_deriv a z) (fun z _ => characteristicD_deriv a z)
    (fun z hz => characteristicDD_bound ha ha' (by linarith [realLower z hz])) hne (by linarith) he
  exact ⟨z,h,by simpa [mem_closedBall,dist_eq_norm] using hz,realLower z hz⟩

theorem characteristic_root_of_center_bounds {a : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 1)
    (hslope : 85/100 ≤ (characteristicD a center).re)
    (hres : ‖characteristic a center / characteristicD a center‖ ≤ 1/2000000) :
    ∃ z : ℂ, characteristic a z = 0 ∧ ‖z-center‖ ≤ 1/1000000 ∧ 63224/100000 ≤ z.re := by
  obtain ⟨z,h,hd,hr⟩ := characteristic_root_of_disk_bounds (w := center) (r := 1/1000000)
    ha ha' (by norm_num) (by norm_num [center]) (by linarith) (by linarith) (by linarith)
  exact ⟨z,h,hd,(by norm_num [center] : (63224:ℝ)/100000 ≤ center.re - 1/1000000).trans hr⟩

end OMA.A079411
end

-- CenterScalarCore
section
namespace OMA.A079411.CenterCert

abbrev Pair := ℚ × ℚ

def val (p : Pair) : ℂ := ⟨p.1,p.2⟩
def add (x y : Pair) : Pair := (x.1+y.1,x.2+y.2)
def sub (x y : Pair) : Pair := (x.1-y.1,x.2-y.2)
def mul (x y : Pair) : Pair := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def scale (q : ℚ) (x : Pair) : Pair := (q*x.1,q*x.2)
def pow (z : Pair) : ℕ → Pair
  | 0 => (1,0)
  | n+1 => mul (pow z n) z

def expSum (z : Pair) : ℕ → Pair
  | 0 => (0,0)
  | n+1 => add (expSum z n) (scale (1/n.factorial) (pow z n))

theorem val_add (x y : Pair) : val (add x y) = val x + val y := by apply Complex.ext <;> simp [val,add]
theorem val_sub (x y : Pair) : val (sub x y) = val x - val y := by apply Complex.ext <;> simp [val,sub]
theorem val_mul (x y : Pair) : val (mul x y) = val x * val y := by apply Complex.ext <;> simp [val,mul,Complex.mul_re,Complex.mul_im]
theorem val_scale (q : ℚ) (x : Pair) : val (scale q x) = (q : ℂ) * val x := by
  apply Complex.ext <;> simp [val,scale,Complex.mul_re,Complex.mul_im]
theorem val_pow (x : Pair) (n : ℕ) : val (pow x n) = val x ^ n := by
  induction n with
  | zero => apply Complex.ext <;> simp [val,pow]
  | succ n ih => rw [pow, val_mul, ih, pow_succ]
theorem val_expSum (x : Pair) (n : ℕ) :
    val (expSum x n) = ∑ j ∈ Finset.range n, val x ^ j / j.factorial := by
  induction n with
  | zero => apply Complex.ext <;> simp [val,expSum]
  | succ n ih => rw [expSum, val_add, ih, Finset.sum_range_succ, val_scale, val_pow]; push_cast; ring

theorem norm_le_l1 (p : Pair) (e : ℚ) (h : |p.1| + |p.2| ≤ e) : ‖val p‖ ≤ (e : ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |(p.1:ℝ)|+|(p.2:ℝ)| ≤ (e:ℝ)
  exact_mod_cast h

theorem norm_le_one (p : Pair) (h : p.1^2 + p.2^2 ≤ 1) : ‖val p‖ ≤ 1 := by
  have h' : (p.1:ℝ)^2 + (p.2:ℝ)^2 ≤ 1 := by exact_mod_cast h
  have hs := Complex.sq_norm (val p)
  simp only [Complex.normSq_apply, val, ←sq] at hs
  change ‖val p‖^2 = (p.1:ℝ)^2 + (p.2:ℝ)^2 at hs
  nlinarith [norm_nonneg (val p)]

theorem diff_le (x y : Pair) (e : ℚ) (h : |(sub x y).1| + |(sub x y).2| ≤ e) :
    ‖val x - val y‖ ≤ (e : ℝ) := by rw [←val_sub]; exact norm_le_l1 _ _ h

theorem tri (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by simpa [dist_eq_norm] using dist_triangle x y z

private theorem power_lip {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n-y^n‖ ≤ n * ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : x^(n+1)-y^(n+1) = (x^n-y^n)*x + y^n*(x-y) := by ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow, Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (by simpa using mul_le_mul ih hx (norm_nonneg _) (by positivity))
      (by simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hy) (norm_nonneg (x-y)))

theorem certify_phase (arg rounded final : Pair) (ha : arg.1 ≤ 0)
    (hn : arg.1^2+arg.2^2 ≤ 1) (hr : rounded.1^2+rounded.2^2 ≤ 1)
    (ht : |(sub (expSum arg 17) rounded).1| + |(sub (expSum arg 17) rounded).2| ≤ 1/10000000000000)
    (hf : |(sub (pow rounded 64) final).1| + |(sub (pow rounded 64) final).2| ≤ 1/1000000000000) :
    ‖Complex.exp (64 * val arg) - val final‖ ≤ 1/100000000000 := by
  have hain := norm_le_one arg hn
  have hb := Complex.exp_bound hain (by decide : 0 < 17)
  have hb' : ‖Complex.exp (val arg)-val (expSum arg 17)‖ ≤ 1/100000000000000 := by
    rw [val_expSum]
    refine hb.trans ?_
    have hh : ‖val arg‖ ^ 17 ≤ 1 := pow_le_one₀ (norm_nonneg _) hain
    norm_num [Nat.factorial] at *
    linarith
  have htx := diff_le _ _ _ ht
  have hf' := diff_le _ _ _ hf
  push_cast at htx hf'
  have hs : ‖Complex.exp (val arg) - val rounded‖ ≤ 11/100000000000000 := by
    linarith [tri (Complex.exp (val arg)) (val (expSum arg 17)) (val rounded)]
  have hu : ‖Complex.exp (val arg)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]; change (arg.1:ℝ) ≤ 0; exact_mod_cast ha
  have hp := power_lip hu (norm_le_one rounded hr) 64
  rw [val_pow] at hf'
  rw [show (64:ℂ) = (↑(64:ℕ):ℂ) by norm_num,Complex.exp_nat_mul]
  norm_num only [Nat.cast_ofNat] at hp
  linarith [tri (Complex.exp (val arg)^64) (val rounded^64) (val final)]

end OMA.A079411.CenterCert
end

-- CenterLogs
section
namespace OMA.A079411.CenterCert

abbrev qa : ℚ := 73205080756888 / 100000000000000
abbrev qu : ℚ := -69314718055995 / 100000000000000
abbrev qv : ℚ := -100505253874238 / 100000000000000
abbrev ql : ℚ := -31190535818244 / 100000000000000

noncomputable def alpha : ℝ := Real.sqrt 3 - 1

theorem alpha_bounds : (73205080756887:ℝ)/100000000000000 ≤ alpha ∧
    alpha ≤ (73205080756889:ℝ)/100000000000000 := by
  unfold alpha
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ)), Real.sqrt_nonneg (3:ℝ)]

theorem u_bounds : |-Real.log 2 - (qu : ℝ)| ≤ 2/10000000000 := by
  obtain ⟨h,h'⟩ := abs_le.mp Real.log_two_near_10
  apply abs_le.mpr
  norm_num [qu] at *
  constructor <;> linarith

def logSum (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => logSum x n + x ^ (n+1) / (n+1 : ℕ)

theorem cast_logSum (x : ℚ) (n : ℕ) :
    ((logSum x n : ℚ):ℝ) = ∑ i ∈ Finset.range n, (x:ℝ)^(i+1)/(i+1) := by
  induction n with
  | zero => simp [logSum]
  | succ n ih => rw [logSum,Finset.sum_range_succ]; push_cast; rw [ih]

private theorem rational_log_bound (x lo hi : ℚ) (h : |x| < 1)
    (low : lo ≤ -(logSum x 24) - |x|^25/(1-|x|))
    (high : -(logSum x 24) + |x|^25/(1-|x|) ≤ hi) :
    (lo:ℝ) ≤ Real.log (1-(x:ℝ)) ∧ Real.log (1-(x:ℝ)) ≤ (hi:ℝ) := by
  have h' : |(x:ℝ)| < 1 := by exact_mod_cast h
  have ht := abs_le.mp (Real.abs_log_sub_add_sum_range_le h' 24)
  rw [←cast_logSum] at ht
  have low' : (lo:ℝ) ≤ -(logSum x 24 : ℚ) - |(x:ℝ)|^25/(1-|(x:ℝ)|) := by exact_mod_cast low
  have high' : -(logSum x 24 : ℚ) + |(x:ℝ)|^25/(1-|(x:ℝ)|) ≤ (hi:ℝ) := by exact_mod_cast high
  constructor <;> linarith [ht.1,ht.2]

private theorem alpha_log_bounds : |Real.log alpha - (ql:ℝ)| ≤ 1/100000000000 := by
  let l : ℚ := 73205080756887/100000000000000
  let u : ℚ := 73205080756889/100000000000000
  have hA : (l:ℝ) ≤ alpha ∧ alpha ≤ (u:ℝ) := by norm_num [l,u]; exact alpha_bounds
  have hlo := (rational_log_bound (1-l) (ql-1/100000000000) (ql+1/100000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
  have hhi := (rational_log_bound (1-u) (ql-1/100000000000) (ql+1/100000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  push_cast at hlo hhi
  rw [sub_sub_cancel] at hlo hhi
  have hlp : (0:ℝ) < l := by norm_num [l]
  have hm := Real.log_le_log hlp hA.1
  have hm' := Real.log_le_log (hlp.trans_le hA.1) hA.2
  have lower := hlo.trans hm
  have upper := hm'.trans hhi
  norm_num [ql] at lower upper ⊢
  exact abs_le.mpr ⟨by linarith only [lower],by linarith only [upper]⟩

theorem v_bounds : |Real.log (alpha/2) - (qv : ℝ)| ≤ 3/10000000000 := by
  have ha := alpha_bounds.1
  rw [Real.log_div (by linarith : alpha ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  obtain ⟨hu,hu'⟩ := abs_le.mp u_bounds
  obtain ⟨hl,hl'⟩ := abs_le.mp alpha_log_bounds
  apply abs_le.mpr
  norm_num [qu,qv,ql] at *
  constructor <;> linarith

end OMA.A079411.CenterCert
end

-- CenterScalars
section
namespace OMA.A079411.CenterCert

private abbrev centQ : Pair := (6322485/10000000,4069473/100000)
private abbrev smallU : Pair := (898263718785394/10^15,-423698716541436/10^15)
private abbrev smallV : Pair := (794722155016364/10^15,-590554796114508/10^15)
private abbrev fullU : Pair := (-643727030621/10^12,-43127450694/10^12)
private abbrev fullV : Pair := (-528759113327/10^12,31571152210/10^12)

private theorem centerQ_eq : val centQ = center := by apply Complex.ext <;> norm_num [val,centQ,center]

private theorem phase_argument (q : ℚ) : 64 * val (scale (q/64) centQ) = (q:ℂ)*center := by
  rw [val_scale,centerQ_eq];push_cast;ring

set_option maxRecDepth 40000 in
set_option maxHeartbeats 500000 in
private theorem exact_u : ‖phase (qu : ℝ) center - val fullU‖ ≤ 1/100000000000 := by
  have h := certify_phase (scale (qu/64) centQ) smallU fullU (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [phase_argument] at h
  unfold phase
  rw [show (((qu : ℝ) : ℂ)) = (qu : ℂ) by norm_num [qu]]
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 500000 in
private theorem exact_v : ‖phase (qv : ℝ) center - val fullV‖ ≤ 1/100000000000 := by
  have h := certify_phase (scale (qv/64) centQ) smallV fullV (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [phase_argument] at h
  unfold phase
  rw [show (((qv : ℝ) : ℂ)) = (qv : ℂ) by norm_num [qv]]
  exact h

theorem phase_stability_at {z : ℂ} {u v : ℝ} (hz : 0 ≤ z.re) (hu : u ≤ 0) (hv : v ≤ 0) :
    ‖phase u z - phase v z‖ ≤ ‖z‖ * |u-v| := by
  let S := {z : ℂ | z.re ≤ 0}
  have h (t : ℝ) (ht : t ≤ 0) : (t:ℂ)*z ∈ S := by
    change ((t:ℂ)*z).re ≤ 0
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      using mul_nonpos_of_nonpos_of_nonneg ht hz
  have hd := (convex_halfSpace_re_le 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (C := (1:ℝ)) (fun z hz => by rw [Complex.norm_exp,Real.exp_le_one_iff]; exact hz)
    (h v hv) (h u hu)
  unfold phase
  rw [one_mul,←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hd
  exact hd.trans_eq (mul_comm _ _)

private theorem phase_stability {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    ‖phase u center - phase v center‖ ≤ 42 * |u-v| := by
  have hc : ‖center‖ ≤ 42 := (Complex.norm_le_abs_re_add_abs_im _).trans (by norm_num [center])
  exact (phase_stability_at (by norm_num [center]) hu hv).trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))

private theorem phase_u : ‖phase (-Real.log 2) center - val fullU‖ ≤ 9/1000000000 := by
  have h := phase_stability (neg_nonpos.mpr (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    (by norm_num [qu] : (qu:ℝ) ≤ 0)
  refine (tri _ (phase (qu:ℝ) center) _).trans ((add_le_add (h.trans (mul_le_mul_of_nonneg_left u_bounds (by norm_num))) exact_u).trans ?_)
  norm_num

private theorem phase_v : ‖phase (Real.log (alpha/2)) center - val fullV‖ ≤ 13/1000000000 := by
  obtain ⟨ha,hb⟩ := alpha_bounds
  have h := phase_stability (Real.log_nonpos (by linarith : 0 ≤ alpha/2) (by linarith))
    (by norm_num [qv] : (qv:ℝ) ≤ 0)
  refine (tri _ (phase (qv:ℝ) center) _).trans ((add_le_add (h.trans (mul_le_mul_of_nonneg_left v_bounds (by norm_num))) exact_v).trans ?_)
  norm_num

theorem weighted_perturb {a b u v x y : ℂ} (ha : ‖a‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖(1+a*u+v)-(1+b*x+y)‖ ≤ ‖a-b‖ + ‖u-x‖ + ‖v-y‖ := by
  have he : (1+a*u+v)-(1+b*x+y) = (a-b)*x + a*(u-x) + (v-y) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_add_le ((a-b)*x) (a*(u-x))).trans ?_) (le_refl _)
  rw [norm_mul,norm_mul]
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_left hx (norm_nonneg (a-b)))
    (by simpa using mul_le_mul_of_nonneg_right ha (norm_nonneg (u-x)))

private theorem small_residual : ‖characteristic alpha center‖ ≤ 4/10000000 := by
  have ha := alpha_bounds
  have han : ‖(alpha:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_of_nonneg (by linarith [ha.1])]; linarith [ha.2]
  have haf : ‖(alpha:ℂ)-(qa:ℂ)‖ ≤ 1/10000000000000 := by
    have he : (qa:ℂ) = ((qa:ℝ):ℂ) := by norm_num [qa]
    rw [he,←Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    norm_num [qa]
    constructor <;> linarith [ha.1,ha.2]
  let W : Pair := add (add (1,0) (scale qa fullU)) fullV
  have hW : ‖val W‖ ≤ 34/100000000 := by
    have b := norm_le_l1 W (34/100000000) (by decide +kernel)
    norm_num at b ⊢
    exact b
  have hw : val W = 1 + (qa:ℂ) * val fullU + val fullV := by
    change val (add (add (1,0) (scale qa fullU)) fullV) = _
    rw [val_add,val_add,val_scale];congr 2;apply Complex.ext <;> norm_num [val]
  have hu : ‖val fullU‖ ≤ 1 := norm_le_one _ (by decide +kernel)
  have hd := weighted_perturb (b := (qa:ℂ)) (u := phase (-Real.log 2) center)
    (v := phase (Real.log (alpha/2)) center) (y := val fullV) han hu
  change ‖(characteristic alpha center) - (1 + (qa:ℂ)*val fullU + val fullV)‖ ≤ _ at hd
  rw [←hw] at hd
  have htriangle : ‖characteristic alpha center‖ ≤ ‖characteristic alpha center-val W‖ + ‖val W‖ := by
    simpa using tri (characteristic alpha center) (val W) 0
  linarith [phase_u,phase_v]

theorem real_part_error {w : ℂ} {q : Pair} {e : ℝ} (h : ‖w-val q‖ ≤ e) :
    |w.re-(q.1:ℝ)| ≤ e := (Complex.abs_re_le_norm _).trans h

theorem center_slope : 85/100 ≤ (characteristicD alpha center).re := by
  have hure := (abs_le.mp (real_part_error phase_u)).2
  have hvre := (abs_le.mp (real_part_error phase_v)).2
  have hu := (abs_le.mp u_bounds).2
  have hv := (abs_le.mp v_bounds).2
  norm_num [fullU,fullV,qu,qv] at hure hvre hu hv
  have ha := alpha_bounds.1
  have ha' : (732:ℝ)/1000 ≤ alpha := by linarith
  have hur : (6437:ℝ)/10000 ≤ -(phase (-Real.log 2) center).re := by linarith
  have hvr : (5287:ℝ)/10000 ≤ -(phase (Real.log (alpha/2)) center).re := by linarith
  have hul : (693:ℝ)/1000 ≤ Real.log 2 := by linarith
  have hvl : (1005:ℝ)/1000 ≤ -Real.log (alpha/2) := by linarith
  have hprod : (732:ℝ)/1000 * ((6437/10000) * (693/1000)) + (5287/10000) * (1005/1000) ≤
      alpha * (-(phase (-Real.log 2) center).re * Real.log 2) +
       -(phase (Real.log (alpha/2)) center).re * (-Real.log (alpha/2)) := by gcongr
  unfold characteristicD
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,zero_add]
  linarith only [hprod]

theorem center_correction : ‖characteristic alpha center / characteristicD alpha center‖ ≤ 1/2000000 := by
  have hb := center_slope.trans (Complex.re_le_norm _)
  rw [norm_div]
  apply (div_le_iff₀ (by linarith : 0 < ‖characteristicD alpha center‖)).mpr
  linarith [small_residual]

theorem root_exists : ∃ z : ℂ, characteristic alpha z = 0 ∧ ‖z-center‖ ≤ 1/1000000 ∧
    63224/100000 ≤ z.re := by
  have a := alpha_bounds
  exact characteristic_root_of_center_bounds (by linarith [a.1]) (by linarith [a.2])
    center_slope center_correction

theorem root_exists_cpow : ∃ z : ℂ,
    1 + (alpha:ℂ) * (2:ℂ)^(-z) + ((alpha/2:ℝ):ℂ)^z = 0 ∧
    ‖z-center‖ ≤ 1/1000000 ∧ 63224/100000 ≤ z.re := by
  obtain ⟨z,hz,hd,hr⟩ := root_exists
  refine ⟨z,?_,hd,hr⟩
  have ha : 0 < alpha/2 := by linarith [alpha_bounds.1]
  have hne : ((alpha/2:ℝ):ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0),Complex.cpow_def_of_ne_zero hne,
    ←Complex.ofReal_log ha.le]
  simpa [characteristic,phase] using hz

end OMA.A079411.CenterCert
end

-- CompactRoots
section
namespace OMA.A079411.CenterCert

structure PhaseData where
  small : Pair
  full : Pair

structure RootData where
  w : Pair
  u : PhaseData
  v : PhaseData

def phaseOK (q : ℚ) (w : Pair) (p : PhaseData) : Prop :=
  let arg := scale (q/64) w
  arg.1 ≤ 0 ∧ arg.1^2 + arg.2^2 ≤ 1 ∧ p.small.1^2 + p.small.2^2 ≤ 1 ∧
  |(sub (expSum arg 17) p.small).1| + |(sub (expSum arg 17) p.small).2| ≤ 1/10^13 ∧
  |(sub (pow p.small 64) p.full).1| + |(sub (pow p.small 64) p.full).2| ≤ 1/10^12

instance (q : ℚ) (w : Pair) (p : PhaseData) : Decidable (phaseOK q w p) := by
  unfold phaseOK; infer_instance

def rootOK (d : RootData) : Prop :=
  let W := add (add (1,0) (scale qa d.u.full)) d.v.full
  1/2 ≤ d.w.1 ∧ |d.w.1|+|d.w.2| ≤ 60 ∧ phaseOK qu d.w d.u ∧ phaseOK qv d.w d.v ∧
  d.u.full.1^2 + d.u.full.2^2 ≤ 1 ∧ |W.1|+|W.2| ≤ 3355/10^9 ∧
  d.u.full.1 ≤ -633/1000 ∧ d.v.full.1 ≤ -5287/10000

instance (d : RootData) : Decidable (rootOK d) := by unfold rootOK; infer_instance

private theorem exact_phase {q : ℚ} {w : Pair} {p : PhaseData} (hc : phaseOK q w p) :
    ‖phase (q:ℝ) (val w) - val p.full‖ ≤ 1/10^11 := by
  obtain ⟨ha,hn,hr,ht,hf⟩ := hc
  have h := certify_phase _ _ _ ha hn hr ht hf
  have e : 64 * val (scale (q/64) w) = (q:ℂ)*val w := by rw [val_scale];push_cast;ring
  rw [e] at h
  have eq : ((q : ℝ):ℂ) = (q:ℂ) := by exact_mod_cast (rfl : q=q)
  unfold phase;rw [eq];norm_num at h ⊢;exact h

private theorem phase_enclosures {d : RootData} (hc : rootOK d) :
    ‖phase (-Real.log 2) (val d.w) - val d.u.full‖ ≤ 13/10^9 ∧
    ‖phase (Real.log (alpha/2)) (val d.w) - val d.v.full‖ ≤ 19/10^9 := by
  obtain ⟨hre,hl,hu,hv,_⟩ := hc
  have h0 : 0 ≤ (val d.w).re := by
    change (0:ℝ) ≤ (d.w.1:ℝ);exact_mod_cast (le_trans (by norm_num : (0:ℚ) ≤ 1/2) hre)
  have hnorm : ‖val d.w‖ ≤ 60 := by simpa using norm_le_l1 d.w 60 hl
  have us := phase_stability_at h0 (neg_nonpos.mpr (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    (by norm_num [qu] : (qu:ℝ) ≤ 0)
  have ha := alpha_bounds
  have vs := phase_stability_at h0 (Real.log_nonpos (by linarith [ha.1] : 0 ≤ alpha/2) (by linarith [ha.2]))
    (by norm_num [qv] : (qv:ℝ) ≤ 0)
  have u1 := us.trans (mul_le_mul hnorm u_bounds (abs_nonneg _) (by norm_num))
  have v1 := vs.trans (mul_le_mul hnorm v_bounds (abs_nonneg _) (by norm_num))
  constructor
  · refine (tri _ (phase (qu:ℝ) (val d.w)) _).trans ((add_le_add u1 (exact_phase hu)).trans ?_)
    norm_num
  · refine (tri _ (phase (qv:ℝ) (val d.w)) _).trans ((add_le_add v1 (exact_phase hv)).trans ?_)
    norm_num

private theorem compact_residual {d : RootData} (hc : rootOK d) :
    ‖characteristic alpha (val d.w)‖ ≤ 339/10^8 := by
  obtain ⟨hu,hv⟩ := phase_enclosures hc
  obtain ⟨_,_,_,_,hn,hW,_,_⟩ := hc
  let W := add (add (1,0) (scale qa d.u.full)) d.v.full
  have hw : ‖val W‖ ≤ (3355:ℝ)/10^9 := by
    have h := norm_le_l1 W (3355/10^9) hW
    norm_num at h ⊢;exact h
  have hw' : val W = 1 + (qa:ℂ)*val d.u.full + val d.v.full := by
    change val (add (add (1,0) (scale qa d.u.full)) d.v.full) = _
    rw [val_add,val_add,val_scale];congr 2;apply Complex.ext <;> norm_num [val]
  have ha := alpha_bounds
  have han : ‖(alpha:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_of_nonneg (by linarith [ha.1])];linarith [ha.2]
  have hqa : ‖(alpha:ℂ)-(qa:ℂ)‖ ≤ 1/10^13 := by
    rw [show (qa:ℂ) = ((qa:ℝ):ℂ) by norm_num [qa],←Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr;norm_num [qa];constructor <;> linarith [ha.1,ha.2]
  have hd := weighted_perturb (b := (qa:ℂ)) (u := phase (-Real.log 2) (val d.w))
    (v := phase (Real.log (alpha/2)) (val d.w)) (y := val d.v.full) han (norm_le_one _ hn)
  change ‖(characteristic alpha (val d.w)) - (1 + (qa:ℂ)*val d.u.full + val d.v.full)‖ ≤ _ at hd
  rw [←hw'] at hd
  have ht : ‖characteristic alpha (val d.w)‖ ≤ ‖characteristic alpha (val d.w)-val W‖ + ‖val W‖ := by
    simpa using tri (characteristic alpha (val d.w)) (val W) 0
  linarith

private theorem compact_slope {d : RootData} (hc : rootOK d) :
    85/100 ≤ (characteristicD alpha (val d.w)).re := by
  have ⟨hp,hq⟩ := phase_enclosures hc
  have hure := (abs_le.mp (real_part_error hp)).2
  have hvre := (abs_le.mp (real_part_error hq)).2
  obtain ⟨_,_,_,_,_,_,huf,hvf⟩ := hc
  have huf' : (d.u.full.1:ℝ) ≤ -633/1000 := by exact_mod_cast huf
  have hvf' : (d.v.full.1:ℝ) ≤ -5287/10000 := by exact_mod_cast hvf
  have hu := (abs_le.mp u_bounds).2
  have hv := (abs_le.mp v_bounds).2
  norm_num [qu,qv] at hu hv
  have ha' : (732:ℝ)/1000 ≤ alpha := by linarith [alpha_bounds.1]
  have hur : (6329:ℝ)/10000 ≤ -(phase (-Real.log 2) (val d.w)).re := by linarith
  have hvr : (5286:ℝ)/10000 ≤ -(phase (Real.log (alpha/2)) (val d.w)).re := by linarith
  have hul : (693:ℝ)/1000 ≤ Real.log 2 := by linarith
  have hvl : (1005:ℝ)/1000 ≤ -Real.log (alpha/2) := by linarith
  have hprod : (732:ℝ)/1000 * ((6329/10000) * (693/1000)) + (5286/10000) * (1005/1000) ≤
      alpha * (-(phase (-Real.log 2) (val d.w)).re * Real.log 2) +
       -(phase (Real.log (alpha/2)) (val d.w)).re * (-Real.log (alpha/2)) := by gcongr
  unfold characteristicD
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,zero_add]
  linarith only [hprod]

private abbrev tableau : Fin 3 → RootData := ![
  ⟨(5755201/10^7,22173965/10^6),
   ⟨(965266069690002/10^15,-236373734488437/10^15),(-633044848958/10^12,-222608763422/10^12)⟩,
   ⟨(931524787720238/10^15,-338153937571075/10^15),(-536579039236/10^12,162961057684/10^12)⟩⟩,
  ⟨(6322485/10^7,4069473/10^5),
   ⟨(898263718785394/10^15,-423698716541436/10^15),(-643727030621/10^12,-43127450694/10^12)⟩,
   ⟨(794722155016364/10^15,-590554796114508/10^15),(-528759113327/10^12,31571152210/10^12)⟩⟩,
  ⟨(6133881/10^7,5921223/10^5),
   ⟨(796016810336086/10^15,-594271492188229/10^15),(-640357874843/10^12,131198088553/10^12)⟩,
   ⟨(592209579247720/10^15,-793855765011982/10^15),(-531225628851/10^12,-96040441697/10^12)⟩⟩]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1200000 in
private theorem tableau_ok (i : Fin 3) : rootOK (tableau i) := by fin_cases i <;> decide +kernel

def compactCenter (i : Fin 3) : ℂ := val (tableau i).w

@[simp] theorem compactCenter_zero : compactCenter 0 = ⟨5755201/10^7,22173965/10^6⟩ := by
  apply Complex.ext <;> norm_num [compactCenter,tableau,val]
@[simp] theorem compactCenter_one : compactCenter 1 = center := by
  apply Complex.ext <;> norm_num [compactCenter,tableau,val,center]
@[simp] theorem compactCenter_two : compactCenter 2 = ⟨6133881/10^7,5921223/10^5⟩ := by
  change val ((6133881/10^7,5921223/10^5):Pair) = _
  apply Complex.ext <;> norm_num [val]

theorem compact_center_bounds (i : Fin 3) :
    85/100 ≤ (characteristicD alpha (compactCenter i)).re ∧
    ‖characteristic alpha (compactCenter i) / characteristicD alpha (compactCenter i)‖ ≤ 4/10^6 := by
  unfold compactCenter
  have h := compact_slope (tableau_ok i)
  refine ⟨h,?_⟩
  have hs := h.trans (Complex.re_le_norm _)
  rw [norm_div]
  apply (div_le_iff₀ (by linarith : 0 < ‖characteristicD alpha (val (tableau i).w)‖)).mpr
  change ‖characteristic alpha (val (tableau i).w)‖ ≤ _
  change 85/100 ≤ ‖characteristicD alpha (val (tableau i).w)‖ at hs
  linarith [compact_residual (tableau_ok i)]

theorem compact_roots : ∃ s : Fin 3 → ℂ, ∀ i,
    1 + (alpha:ℂ) * (2:ℂ)^(-s i) + ((alpha/2:ℝ):ℂ)^(s i) = 0 ∧
    ‖s i-compactCenter i‖ ≤ 1/100000 ∧ (compactCenter i).re-1/100000 ≤ (s i).re := by
  apply Classical.axiomOfChoice (r := fun i (z : ℂ) =>
    1 + (alpha:ℂ) * (2:ℂ)^(-z) + ((alpha/2:ℝ):ℂ)^z = 0 ∧
      ‖z-compactCenter i‖ ≤ 1/100000 ∧ (compactCenter i).re-1/100000 ≤ z.re)
  intro i
  have ⟨hs,he⟩ := compact_center_bounds i
  have hw : 1/2 ≤ (compactCenter i).re := by
    change (1:ℝ)/2 ≤ ((tableau i).w.1:ℝ)
    have hh : ((1/2:ℚ):ℝ) ≤ ((tableau i).w.1:ℝ) := Rat.cast_le.mpr (tableau_ok i).1
    norm_num at hh ⊢;exact hh
  have ha := alpha_bounds
  obtain ⟨z,hz,hd,hr⟩ := characteristic_root_of_disk_bounds (a := alpha) (w := compactCenter i) (r := 1/100000)
    (by linarith [ha.1]) (by linarith [ha.2]) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨z,?_,hd,hr⟩
  have hpos : 0 < alpha/2 := by linarith [ha.1]
  have hne : ((alpha/2:ℝ):ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0),Complex.cpow_def_of_ne_zero hne,
    ←Complex.ofReal_log hpos.le]
  simpa [characteristic,phase] using hz

def compactCenterQ (i : Fin 3) : Pair := (tableau i).w
def compactCoefA (i : Fin 3) : Pair := scale qa (tableau i).u.full
def compactCoefB (i : Fin 3) : Pair := (tableau i).v.full

@[simp] theorem compactCenterQ_val (i : Fin 3) : val (compactCenterQ i) = compactCenter i := rfl

theorem compact_center_size (i : Fin 3) :
    0 ≤ (compactCenter i).re ∧ (compactCenter i).re ≤ 7/10 ∧ ‖compactCenter i+1‖ ≤ 61 := by
  have hh : ∀ j : Fin 3, 0 ≤ (tableau j).w.1 ∧ (tableau j).w.1 ≤ 7/10 ∧
    |(tableau j).w.1+1| + |(tableau j).w.2| ≤ 61 := by decide +kernel
  have ⟨h1,h2,h3⟩ := hh i
  refine ⟨?_,?_,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  · change (0:ℝ) ≤ ((tableau i).w.1:ℝ);exact_mod_cast h1
  · change ((tableau i).w.1:ℝ) ≤ 7/10
    have he : ((tableau i).w.1:ℝ) ≤ ((7/10:ℚ):ℝ) := Rat.cast_le.mpr h2
    norm_num at he ⊢;exact he
  · simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,add_zero]
    change |((tableau i).w.1:ℝ)+1| + |((tableau i).w.2:ℝ)| ≤ 61
    exact_mod_cast h3

theorem compact_coefficient_bounds (i : Fin 3) :
    ‖(alpha:ℂ)*phase (-Real.log 2) (compactCenter i) - val (compactCoefA i)‖ ≤ 14/10^9 ∧
    ‖phase (Real.log (alpha/2)) (compactCenter i) - val (compactCoefB i)‖ ≤ 19/10^9 := by
  have ⟨hu,hv⟩ := phase_enclosures (tableau_ok i)
  refine ⟨?_,hv⟩
  have ha := alpha_bounds
  have han : ‖(alpha:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_of_nonneg (by linarith [ha.1])];linarith [ha.2]
  have hqa : ‖(alpha:ℂ)-(qa:ℂ)‖ ≤ 1/10^13 := by
    rw [show (qa:ℂ) = ((qa:ℝ):ℂ) by norm_num [qa],←Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr;norm_num [qa];constructor <;> linarith [ha.1,ha.2]
  have hn := norm_le_one _ (tableau_ok i).2.2.2.2.1
  let u := phase (-Real.log 2) (val (tableau i).w)
  let v := val (tableau i).u.full
  change ‖(alpha:ℂ)*u - val (scale qa (tableau i).u.full)‖ ≤ _
  rw [val_scale,show (alpha:ℂ)*u-(qa:ℂ)*v = (alpha:ℂ)*(u-v) + ((alpha:ℂ)-(qa:ℂ))*v by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hL := mul_le_mul han hu (norm_nonneg _) (by norm_num)
  have hR := mul_le_mul hqa hn (norm_nonneg _) (by positivity)
  change ‖(alpha:ℂ)‖ * ‖u-v‖ ≤ _ at hL
  change ‖(alpha:ℂ)-(qa:ℂ)‖ * ‖v‖ ≤ _ at hR
  linarith

private theorem centers_apart {i j : Fin 3} (h : i ≠ j) : 1 ≤ ‖compactCenter i-compactCenter j‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have H : ∀ i j : Fin 3, i ≠ j → (1:ℚ) ≤ |(tableau i).w.2 - (tableau j).w.2| := by decide +kernel
  change (1:ℝ) ≤ |((tableau i).w.2:ℝ) - ((tableau j).w.2:ℝ)|
  exact_mod_cast H i j h

theorem compact_disks_injective {s : Fin 3 → ℂ} (h : ∀ i, ‖s i-compactCenter i‖ ≤ 1/100000) :
    Function.Injective s := by
  intro i j he
  by_contra hij
  have hi := h i
  have hj := h j
  rw [he] at hi
  have ht := tri (compactCenter i) (s j) (compactCenter j)
  rw [norm_sub_rev (compactCenter i) (s j)] at ht
  linarith [centers_apart hij]

end OMA.A079411.CenterCert
end

-- Trapezoid
section
open MeasureTheory Set

namespace A079411

private theorem semiconvex {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (h : ∀ x, HasDerivAt f (f' x) x) (h' : ∀ x, HasDerivAt f' (f'' x) x)
    (lo : ∀ x ∈ Icc a b, -M ≤ f'' x) :
    ConvexOn ℝ (Icc a b) (fun x => f x + M * x ^ 2 / 2) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => f' x + M*x)
    (f'' := fun x => f'' x + M) (convex_Icc a b)
  · exact ((fun x => (h x).continuousAt) |> continuous_iff_continuousAt.mpr).continuousOn.add
      (by fun_prop)
  · intro x hx
    have q := ((hasDerivAt_id x).pow 2).const_mul M |>.div_const 2
    convert ((h x).add q).hasDerivWithinAt using 1 <;> first | rfl | (norm_num [id] <;> ring)
  · intro x hx
    convert ((h' x).add ((hasDerivAt_id x).const_mul M)).hasDerivWithinAt using 1 <;> first | rfl | (norm_num [id] <;> ring)
  · intro x hx
    linarith [lo x (interior_subset hx)]

private theorem chord_upper {f f' f'' : ℝ → ℝ} {a b M x : ℝ}
    (h : ∀ x, HasDerivAt f (f' x) x) (h' : ∀ x, HasDerivAt f' (f'' x) x)
    (lo : ∀ x ∈ Icc a b, -M ≤ f'' x) (ha : a < b) (hx : x ∈ Icc a b) (hM : 0 ≤ M) :
    f x ≤ (b-x)/(b-a)*f a + (x-a)/(b-a)*f b + M * (b-a)^2 / 8 := by
  let t := (x-a)/(b-a)
  let q := (b-x)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr ha.le)
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ha.le)
  have sum : q+t=1 := by dsimp [q,t]; field_simp [sub_ne_zero.mpr ha.ne']; ring
  have interp : q*a+t*b=x := by dsimp [q,t]; field_simp [sub_ne_zero.mpr ha.ne']; ring
  have c := (semiconvex h h' lo).2 (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) hq ht sum
  simp only [smul_eq_mul,interp] at c
  have curve : q*a^2+t*b^2-x^2=(x-a)*(b-x) := by dsimp [q,t]; field_simp [sub_ne_zero.mpr ha.ne']; ring
  have bnd : M*((x-a)*(b-x)) ≤ M*(b-a)^2/4 := by
    nlinarith [mul_nonneg hM (sq_nonneg (2*x-a-b))]
  change f x ≤ q*f a+t*f b+_
  nlinarith [congrArg (fun z : ℝ => M*z) curve]

theorem trapezoid_abs {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (h : ∀ x, HasDerivAt f (f' x) x) (h' : ∀ x, HasDerivAt f' (f'' x) x)
    (curvature : ∀ x ∈ Icc a b, |f'' x| ≤ M) (ha : a < b) :
    (∫ x in a..b, |f x|) ≤ (b-a)/2*(|f a|+|f b|)+(b-a)^3*M/8 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (curvature a (left_mem_Icc.mpr ha.le))
  let slope := (|f b|-|f a|)/(b-a)
  let base := |f a|+M*(b-a)^2/8
  let g := fun x : ℝ => base+slope*(x-a)
  have pwise (x : ℝ) (hx : x ∈ Icc a b) : |f x| ≤ g x := by
    have l := chord_upper h h' (fun t ht => (abs_le.mp (curvature t ht)).1) ha hx hM
    have u := chord_upper (fun x => (h x).neg) (fun x => (h' x).neg)
      (fun t ht => neg_le_neg (abs_le.mp (curvature t ht)).2) ha hx hM
    have q : 0 ≤ (b-x)/(b-a) := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ha.le)
    have t : 0 ≤ (x-a)/(b-a) := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr ha.le)
    have comb : g x = (b-x)/(b-a)*|f a|+(x-a)/(b-a)*|f b|+M*(b-a)^2/8 := by
      dsimp [g,base,slope]; field_simp [sub_ne_zero.mpr ha.ne']; ring
    rw [comb, abs_le]
    constructor
    · simp only [Pi.neg_apply] at u
      linarith [mul_le_mul_of_nonneg_left (neg_le_abs (f a)) q,
        mul_le_mul_of_nonneg_left (neg_le_abs (f b)) t]
    · linarith [mul_le_mul_of_nonneg_left (le_abs_self (f a)) q,
        mul_le_mul_of_nonneg_left (le_abs_self (f b)) t]
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have hg : Continuous g := by dsimp [g]; fun_prop
  calc
    _ ≤ ∫ x in a..b, g x := intervalIntegral.integral_mono_on ha.le
      (hc.abs.intervalIntegrable _ _) (hg.intervalIntegrable _ _) pwise
    _ = (base*(b-a)+slope*(b-a)^2/2)-(base*(a-a)+slope*(a-a)^2/2) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => base*(x-a)+slope*(x-a)^2/2) _ (hg.intervalIntegrable _ _)
      intro x hx
      have d := (hasDerivAt_id x).sub_const a
      convert ((d.const_mul base).add (((d.pow 2).const_mul slope).div_const 2)) using 1 <;> first | rfl | (norm_num [id,g] <;> ring)
    _ = _ := by dsimp [base,slope]; field_simp [sub_ne_zero.mpr ha.ne']; ring

noncomputable def kernelSum {ι : Type*} [Fintype ι] (c z : ι → ℂ) (x : ℝ) : ℝ :=
  (∑ i, c i * Complex.exp (z i * (x : ℂ))).re

theorem kernelSum_deriv {ι : Type*} [Fintype ι] (c z : ι → ℂ) (x : ℝ) :
    HasDerivAt (kernelSum c z) (kernelSum (fun i => c i*z i) z x) x := by
  apply HasDerivAt.real_of_complex (e := fun y => ∑ i, c i * Complex.exp (z i*y))
  apply HasDerivAt.fun_sum
  intro i _
  have h := (Complex.hasDerivAt_exp (z i*(x:ℂ))).comp (x:ℂ)
    ((hasDerivAt_id (x:ℂ)).const_mul (z i))
  simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using h.const_mul (c i)

theorem kernelSum_abs {ι : Type*} [Fintype ι] (c z : ι → ℂ) (x : ℝ) :
    |kernelSum c z x| ≤ ∑ i, ‖c i‖ * Real.exp ((z i).re * x) := by
  apply (Complex.abs_re_le_norm _).trans
  simpa [norm_mul, Complex.norm_exp, Complex.mul_re] using
    (norm_sum_le (Finset.univ : Finset ι) (fun i => c i * Complex.exp (z i*(x:ℂ))))

theorem kernelSum_trapezoid {ι : Type*} [Fintype ι] (c z : ι → ℂ) {a b : ℝ}
    (dec : ∀ i, (z i).re ≤ 0) (ha : a < b) :
    (∫ x in a..b, |kernelSum c z x|) ≤ (b-a)/2*(|kernelSum c z a|+|kernelSum c z b|)+
      (b-a)^3 / 8 * ∑ i, ‖c i‖ * ‖z i‖^2 * Real.exp ((z i).re*a) := by
  rw [div_mul_eq_mul_div ((b-a)^3) 8]
  apply trapezoid_abs (kernelSum_deriv c z) (kernelSum_deriv (fun i => c i*z i) z) _ ha
  intro x hx
  apply (kernelSum_abs _ _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simp only [norm_mul]
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hx.1 (dec i))) (by positivity)

theorem kernelSum_grid {ι : Type*} [Fintype ι] (c z : ι → ℂ) (d : ℝ) (n : ℕ)
    (dec : ∀ i, (z i).re ≤ 0) (hd : 0 < d) :
    (∫ x in 0..(n:ℝ)*d, |kernelSum c z x|) ≤
      ∑ k ∈ Finset.range n, (d/2*(|kernelSum c z ((k:ℝ)*d)|+
        |kernelSum c z (((k:ℝ)+1)*d)|)+d^3/8*
        ∑ i, ‖c i‖*‖z i‖^2*Real.exp ((z i).re*((k:ℝ)*d))) := by
  let grid (k : ℕ) : ℝ := (k:ℝ)*d
  have hc : Continuous (kernelSum c z) := continuous_iff_continuousAt.mpr
    (fun x => (kernelSum_deriv c z x).continuousAt)
  calc
    _ = ∑ k ∈ Finset.range n, ∫ x in grid k..grid (k+1), |kernelSum c z x| := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hc.abs.intervalIntegrable _ _)]
      simp [grid]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      have step : grid (k+1)-grid k=d := by dsimp [grid]; push_cast; ring
      have h := kernelSum_trapezoid c z dec (a := grid k) (b := grid (k+1))
        (by linarith)
      rw [step] at h
      simpa [grid] using h

theorem kernelSum_Ioi {ι : Type*} [Fintype ι] (c z : ι → ℂ) (a : ℝ)
    (dec : ∀ i, (z i).re < 0) :
    (∫ x in Ioi a, |kernelSum c z x|) ≤
      ∑ i, ‖c i‖ * (-Real.exp ((z i).re*a)/(z i).re) := by
  have hi (i : ι) : IntegrableOn (fun x => ‖c i‖*Real.exp ((z i).re*x)) (Ioi a) :=
    (integrableOn_exp_mul_Ioi (dec i) a).const_mul _
  have hsum := integrable_finsetSum (Finset.univ : Finset ι) (fun i _ => hi i)
  have hc : Continuous (kernelSum c z) := continuous_iff_continuousAt.mpr
    (fun x => (kernelSum_deriv c z x).continuousAt)
  have hself : IntegrableOn (fun x => |kernelSum c z x|) (Ioi a) := by
    apply hsum.mono' hc.abs.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by simpa using kernelSum_abs c z x)
  calc
    _ ≤ ∫ x in Ioi a, ∑ i, ‖c i‖*Real.exp ((z i).re*x) :=
      integral_mono hself hsum (kernelSum_abs c z)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      simp_rw [integral_const_mul, integral_exp_mul_Ioi (dec _) a]

end A079411
end

-- KernelNodes
section
namespace A079411.KernelNodes

open OMA.A079411.CenterCert

abbrev Den : ℤ := 1000000000000
abbrev G := ℤ × ℤ
noncomputable def value (a : G) : ℂ := ⟨(a.1:ℝ)/Den, (a.2:ℝ)/Den⟩
def roundMul (a b : G) : G :=
  ((a.1*b.1-a.2*b.2)/Den,(a.1*b.2+a.2*b.1)/Den)

private theorem div_error (k : ℤ) :
    |((k/Den:ℤ):ℝ)/Den - (k:ℝ)/Den^2| ≤ 1/Den := by
  have h₁ := Int.emod_nonneg k (by decide : Den ≠ 0)
  have h₂ := Int.emod_lt_of_pos k (by decide : 0 < Den)
  have h₃ := Int.emod_add_mul_ediv k Den
  have t : ((k%Den:ℤ):ℝ) + (Den:ℝ)*((k/Den:ℤ):ℝ)=(k:ℝ) := by exact_mod_cast h₃
  have h₁' : 0 ≤ ((k%Den:ℤ):ℝ) := by exact_mod_cast h₁
  have h₂' : ((k%Den:ℤ):ℝ) < (Den:ℝ) := by exact_mod_cast h₂
  rw [abs_le]
  norm_num [Den] at t h₂' ⊢
  constructor <;> linarith

theorem roundMul_error (a b : G) : ‖value (roundMul a b)-value a*value b‖ ≤ 2/(Den:ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,value,roundMul]
  have xr := div_error (a.1*b.1-a.2*b.2)
  have xi := div_error (a.1*b.2+a.2*b.1)
  push_cast at xr xi
  convert add_le_add xr xi using 1 <;> ring_nf

def powers (q : G) : ℕ → G
  | 0 => (Den,0)
  | n+1 => roundMul q (powers q n)

theorem powers_error (q : G) (z : ℂ) (ε : ℝ) (hq : ‖value q‖ ≤ 1)
    (hz : ‖z‖ ≤ 1) (he : ‖value q-z‖ ≤ ε) (n : ℕ) :
    ‖value (powers q n)-z^n‖ ≤ n*(2/Den+ε) := by
  induction n with
  | zero => simp [powers,value,Den]; exact sub_self (1:ℂ)
  | succ n ih =>
    let v := value (powers q n)
    have eqn : value (powers q (n+1))-z^(n+1) =
        (value (roundMul q (powers q n))-value q*v) + value q*(v-z^n) + (value q-z)*z^n := by
      rw [powers,pow_succ]; ring
    rw [eqn]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ (‖value (roundMul q (powers q n))-value q*v‖+‖value q*(v-z^n)‖)+‖(value q-z)*z^n‖ :=
        add_le_add_left (norm_add_le _ _) _
      _ ≤ (2/(Den:ℝ)+n*(2/Den+ε))+ε := by
        rw [norm_mul,norm_mul,norm_pow]
        apply add_le_add
        · apply add_le_add (roundMul_error _ _)
          simpa only [one_mul] using mul_le_mul hq ih (norm_nonneg _) (by norm_num [Den])
        · simpa only [mul_one] using mul_le_mul he (pow_le_one₀ (norm_nonneg _) hz)
            (by positivity) ((norm_nonneg _).trans he)
      _ = _ := by push_cast; ring

end A079411.KernelNodes
end

-- NodeCore
section
namespace A079411.KernelNodes
abbrev T3 := G × G × G

def q0 : T3 := ((980613449614,-171595665711),(945204959670,-311058414576),(890619019358,-444138891855))
def q1 : T3 := ((983805819955,-172154292471),(948282058276,-312071059933),(893518414367,-445584778433))
def coeff : T3 := ((835447,493535),(1243370,1505650),(372375,908103))
def start : T3 := ((Den,0),(Den,0),(Den,0))

def next (q x : T3) : T3 :=
  (roundMul q.1 x.1, roundMul q.2.1 x.2.1, roundMul q.2.2 x.2.2)

def dot (c x : G) : ℤ := c.1*x.1+c.2*x.2
def combine (x : T3) : ℤ :=
  dot coeff.1 x.1 + dot coeff.2.1 x.2.1 + dot coeff.2.2 x.2.2

def advance (q : T3) (s : T3 × ℤ) : T3 × ℤ :=
  (next q s.1, s.2+|combine s.1|)

def integrate (q : T3) : ℕ → T3 × ℤ → T3 × ℤ
  | 0, s => s
  | n+1, s => integrate q n (advance q s)

theorem integrate_add (q : T3) (m n : ℕ) (s : T3 × ℤ) :
    integrate q (m+n) s = integrate q n (integrate q m s) := by
  induction m generalizing s with
  | zero => simp [integrate]
  | succ m ih => rw [Nat.succ_add]; exact ih (advance q s)

end A079411.KernelNodes
end

-- NodePhases
section
namespace A079411.KernelNodes
open OMA.A079411.CenterCert

def entry {α:Type*} (x : α × α × α) : Fin 3 → α
 | 0 => x.1
 | 1 => x.2.1
 | 2 => x.2.2

def ratVal (x : G) : Pair := (x.1/Den,x.2/Den)

@[simp] theorem val_ratVal (x : G) : val (ratVal x) = value x := by
  apply Complex.ext <;> simp [ratVal,val,value]

def shiftQ : Bool → ℚ
  | false => 0
  | true => (129/200)^2
def rates : Pair × Pair × Pair :=
  ((5755201/10^7,22173965/10^6),(6322485/10^7,4069473/10^5),(6133881/10^7,5921223/10^5))
def arg (k : Bool) (i : Fin 3) : Pair :=
  ((shiftQ k - (entry rates i).1)/128,-(entry rates i).2/128)
def phaseInts (k : Bool) : T3 := if k then q1 else q0

private theorem phase_bound (a : Pair) (q : G)
    (ha : a.1^2+a.2^2 ≤ 1)
    (h : |(sub (expSum a 17) (ratVal q)).1| + |(sub (expSum a 17) (ratVal q)).2| ≤ 1/10^12) :
    ‖value q-Complex.exp (val a)‖ ≤ 2/10^12 := by
  have hb := Complex.exp_bound (norm_le_one a ha) (by decide : 0 < 17)
  have hb' : ‖Complex.exp (val a)-val (expSum a 17)‖ ≤ 1/10^14 := by
    rw [val_expSum]
    refine hb.trans ?_
    have hh : ‖val a‖ ^ 17 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_le_one a ha)
    norm_num [Nat.factorial] at *; linarith
  have ht := diff_le _ _ _ h
  rw [val_ratVal] at ht
  push_cast at ht
  rw [norm_sub_rev]
  linarith [tri (Complex.exp (val a)) (val (expSum a 17)) (value q)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem near_exp (k : Bool) (i : Fin 3) :
    ‖value (entry (phaseInts k) i) - Complex.exp (val (arg k i))‖ ≤ 2/10^12 := by
  cases k <;> fin_cases i <;> apply phase_bound <;> decide +kernel

theorem phase_contraction (k : Bool) (i : Fin 3) : ‖value (entry (phaseInts k) i)‖ ≤ 1 := by
  rw [← val_ratVal]; apply norm_le_one
  cases k <;> fin_cases i <;> decide +kernel

theorem exp_contraction (k : Bool) (i : Fin 3) : ‖Complex.exp (val (arg k i))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  change (((arg k i).1:ℚ):ℝ) ≤ 0
  exact_mod_cast (show (arg k i).1 ≤ 0 by cases k <;> fin_cases i <;> decide +kernel)

end A079411.KernelNodes
end

-- NodeBound
section
namespace A079411.KernelNodes
open OMA.A079411.CenterCert

def block (q : T3) (n : ℕ) : T3 :=
  (powers q.1 n,powers q.2.1 n,powers q.2.2 n)

theorem iter_at (q : T3) (n : ℕ) :
    integrate q n (start,0) = (block q n, ∑ j ∈ Finset.range n, |combine (block q j)|) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [integrate_add q n 1,ih,Finset.sum_range_succ]
    rfl

noncomputable def cfun (i : Fin 3) : ℂ :=
  ⟨((entry coeff i).1:ℝ)/10^8,-((entry coeff i).2:ℝ)/10^8⟩
noncomputable def zfun (k : Bool) (i : Fin 3) : ℂ := 128 * val (arg k i)

theorem norm_cfun (i : Fin 3) : ‖cfun i‖ ≤ 3/100 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  fin_cases i <;> norm_num [cfun,entry,coeff]

private theorem phase_grid (k : Bool) (i : Fin 3) (n : ℕ) :
    Complex.exp (zfun k i * (((n:ℝ)*(1/128):ℝ):ℂ)) =
      Complex.exp (val (arg k i))^n := by
  rw [←Complex.exp_nat_mul]
  congr 1
  simp [zfun]
  ring

theorem grid_point (k : Bool) (n : ℕ) :
    |kernelSum cfun (zfun k) ((n:ℝ)*(1/128))-
     (combine (block (phaseInts k) n):ℝ)/(10^8 * Den)| ≤
       (3 * (3/100)) * ((n:ℝ)*(4/10^12)) := by
  let q := phaseInts k
  have hw (i : Fin 3) := powers_error (entry q i) (Complex.exp (val (arg k i)))
    (2/10^12) (phase_contraction k i) (exp_contraction k i) (near_exp k i) n
  have grid : kernelSum cfun (zfun k) ((n:ℝ)*(1/128)) =
      (∑ i, cfun i*Complex.exp (val (arg k i))^n).re := by simp only [kernelSum,phase_grid]
  have rounded : (combine (block q n):ℝ)/(10^8 * Den) =
      (∑ i, cfun i * value (powers (entry q i) n)).re := by
    simp [Fin.sum_univ_three,combine,dot,block,cfun,entry,coeff,value,Complex.mul_re]
    ring
  rw [grid,rounded,←Complex.sub_re,← Finset.sum_sub_distrib]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin 3, (3/100:ℝ)*((n:ℝ)*(4/10^12)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [←mul_sub, norm_mul, norm_sub_rev]
      apply mul_le_mul (norm_cfun i) _ (norm_nonneg _) (by norm_num)
      simpa only [show (2/(Den:ℝ)+2/10^12) = 4/10^12 by norm_num [Den]] using hw i
    _ = _ := by simp; ring

theorem grid_point_upper (k : Bool) (n : ℕ) (hn : n ≤ 8192) :
    |kernelSum cfun (zfun k) ((n:ℝ)*(1/128))| ≤
      ((|combine (block (phaseInts k) n)| : ℤ):ℝ)/(10^8*Den)+3/10^9 := by
  have hx := grid_point k n
  have h := abs_sub_abs_le_abs_sub (kernelSum cfun (zfun k) ((n:ℝ)*(1/128)))
    ((combine (block (phaseInts k) n):ℝ)/(10^8*Den))
  have H := h.trans hx
  rw [abs_div,abs_of_pos (show (0:ℝ)<10^8*Den by norm_num [Den])] at H
  push_cast
  have : (n:ℝ) ≤ 8192 := by exact_mod_cast hn
  linarith

end A079411.KernelNodes
end

-- NodeTotals
section
namespace A079411.KernelNodes
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem node_total_zero : (integrate q0 8193 (start,0)).2 = 251892716231737647916 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem node_total_growth : (integrate q1 8193 (start,0)).2 = 799343933927281941834 := by
  decide +kernel
end A079411.KernelNodes
end

-- MeshTotals
section
namespace A079411.KernelNodes

private theorem half_mesh (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f k+f (k+1))/2) ≤ ∑ k ∈ Finset.range (n+1), f k := by
  have h : (∑ k ∈ Finset.range n, (f k+f (k+1))/2)+(f 0+f n)/2 =
      ∑ k ∈ Finset.range (n+1), f k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ _ (n+1), Finset.sum_range_succ _ n, ←ih]
      ring
  linarith [hf 0,hf n]

def total : Bool → ℤ
  | false => 251892716231737647916
  | true => 799343933927281941834

private theorem full_total (k : Bool) :
    (∑ n ∈ Finset.range 8193, |combine (block (phaseInts k) n)|) = total k := by
  have h : (integrate (phaseInts k) 8193 (start,0)).2 = total k := by
    cases k
    · exact node_total_zero
    · exact node_total_growth
  simpa only [iter_at] using h

theorem kernel_mesh_bound (k : Bool) :
  (∑ n ∈ Finset.range 8192, (1/128:ℝ)/2*(|kernelSum cfun (zfun k) ((n:ℝ)*(1/128))|+
      |kernelSum cfun (zfun k) (((n:ℝ)+1)*(1/128))|)) ≤
    if k then 6245/100000 else 1968/100000 := by
  let f (n : ℕ) := |kernelSum cfun (zfun k) ((n:ℝ)*(1/128))|
  let v (n : ℕ) : ℤ := |combine (block (phaseInts k) n)|
  have h : (∑ n ∈ Finset.range 8193, f n) ≤ (total k:ℝ)/(10^8*Den)+8193*(3/10^9) := by
    calc
      _ ≤ ∑ n ∈ Finset.range 8193, ((v n:ℝ)/(10^8*Den)+3/10^9) := by
        apply Finset.sum_le_sum
        intro n hn
        exact grid_point_upper k n (by have := Finset.mem_range.mp hn; omega)
      _ = _ := by
        rw [Finset.sum_add_distrib, ←Finset.sum_div, ←Int.cast_sum, show (∑ n ∈ Finset.range 8193, v n) = total k from full_total k]
        simp
  calc
    _ = (1/128:ℝ)*∑ n ∈ Finset.range 8192, (f n+f (n+1))/2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn; dsimp [f]; push_cast; ring
    _ ≤ (1/128:ℝ)*((total k:ℝ)/(10^8*Den)+8193*(3/10^9)) :=
      mul_le_mul_of_nonneg_left ((half_mesh f (fun n => abs_nonneg _) _).trans h) (by norm_num)
    _ ≤ _ := by cases k <;> norm_num [total,Den]

end A079411.KernelNodes
end

-- TailCentered
section
open MeasureTheory Set OMA.A079411.CenterCert
namespace A079411.KernelNodes

private noncomputable def cbnd : Fin 3 → ℝ := entry (1/100,2/100,1/100)
private theorem cbound (i : Fin 3) : ‖cfun i‖ ≤ cbnd i := by
  have h := Complex.sq_norm (cfun i)
  fin_cases i <;> norm_num [Complex.normSq_apply,cfun,coeff,entry,cbnd] at h ⊢ <;> nlinarith

theorem red (k : Bool) (i : Fin 3) : (zfun k i).re ≤ -3/20 := by
  cases k <;> fin_cases i <;> norm_num [zfun,arg,entry,shiftQ,rates,val,Complex.mul_re]

private theorem csum : (∑ i, ‖cfun i‖) ≤ 4/100 := by
  exact (Finset.sum_le_sum (fun i _ => cbound i)).trans (by norm_num [Fin.sum_univ_three,cbnd,entry])

private theorem cweighted (k : Bool) : (∑ i, ‖cfun i‖*‖zfun k i‖^2) ≤ 75 := by
  calc
    _ ≤ ∑ i, cbnd i*‖zfun k i‖^2 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (cbound i) (by positivity)
    _ ≤ _ := by
      simp_rw [Complex.sq_norm]
      cases k <;> norm_num [Fin.sum_univ_three,cbnd, Complex.sq_norm,Complex.normSq_apply,zfun,arg,entry,shiftQ,rates,val,Complex.mul_re, Complex.mul_im]

private theorem exp_step {z : ℝ} (hz : z ≤ -3/20) (n : ℕ) :
    Real.exp (z*((n:ℝ)*(1/128))) ≤ (864/865 : ℝ)^n := by
  have he := Real.add_one_le_exp (-z/128)
  have hpos := Real.exp_pos (-z/128)
  have h : Real.exp (z/128) ≤ 864/865 := by
    rw [show z/128= -(-z/128) by ring, Real.exp_neg,inv_le_comm₀ hpos (by norm_num)]
    norm_num; linarith
  rw [show z*((n:ℝ)*(1/128))=(n:ℝ)*(z/128) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h n

private theorem curve_bound (k : Bool) :
    (∑ n ∈ Finset.range 8192, (1/128:ℝ)^3/8*
        ∑ i, ‖cfun i‖*‖zfun k i‖^2*Real.exp ((zfun k i).re*((n:ℝ)*(1/128)))) ≤ 39/10000 := by
  have geo : (∑ n ∈ Finset.range 8192, (864/865:ℝ)^n) ≤ 865 := by
    have h := geom_sum_mul_neg (864/865:ℝ) 8192
    have hn : 0 ≤ (864/865:ℝ)^8192 := by positivity
    rw [show (1:ℝ)-864/865 = 1/865 by norm_num] at h
    apply (le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 1/865))
    rw [h,show (865:ℝ)*(1/865)=1 by norm_num]; exact sub_le_self 1 hn
  calc
    _ ≤ ∑ n ∈ Finset.range 8192, ((1/128:ℝ)^3/8*75)*(864/865:ℝ)^n := by
      apply Finset.sum_le_sum; intro n _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ ≤ ∑ i, ‖cfun i‖*‖zfun k i‖^2*(864/865:ℝ)^n := by
          apply Finset.sum_le_sum; intro i _; gcongr; exact exp_step (red k i) n
        _ ≤ _ := by rw [←Finset.sum_mul]; gcongr; exact cweighted k
    _ ≤ _ := by rw [←Finset.mul_sum]; linarith only [geo]

private theorem far_bound (k : Bool) :
    (∫ x in Ioi (64:ℝ), |kernelSum cfun (zfun k) x|) ≤ 6/10000 := by
  apply (kernelSum_Ioi cfun (zfun k) 64 (fun i => (red k i).trans_lt (by norm_num))).trans
  have he : Real.exp (-9) ≤ 1/512 := by
    rw [Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.add_one_le_exp 1
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show 2 ≤ Real.exp 1 by linarith) 9
    norm_num at hp
    simpa [←Real.exp_nat_mul] using hp
  calc
    _ ≤ ∑ i, ‖cfun i‖*((1/512)/(3/20)) := by
      apply Finset.sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [neg_div, ←div_neg]
      apply div_le_div₀ (by norm_num) _ (by norm_num) (by linarith [red k i])
      apply le_trans _ he
      apply Real.exp_le_exp.mpr; linarith [red k i]
    _ ≤ _ := by rw [← Finset.sum_mul]; linarith only [csum]

theorem kernel_center_Ioi (k : Bool) :
    (∫ x in Ioi (0:ℝ), |kernelSum cfun (zfun k) x|) ≤ if k then 67/1000 else 242/10000 := by
  have hd : ∀ i, (zfun k i).re < 0 := fun i => (red k i).trans_lt (by norm_num)
  have hc : Continuous (kernelSum cfun (zfun k)) := continuous_iff_continuousAt.mpr
    (fun x => (kernelSum_deriv _ _ x).continuousAt)
  have hi (i : Fin 3) : IntegrableOn (fun x => ‖cfun i‖*Real.exp ((zfun k i).re*x)) (Ioi (64:ℝ)) :=
    (integrableOn_exp_mul_Ioi (hd i) 64).const_mul _
  have hsum := integrable_finsetSum (Finset.univ : Finset (Fin 3)) (fun i _ => hi i)
  have hh : IntegrableOn (fun x => |kernelSum cfun (zfun k) x|) (Ioi (64:ℝ)) := by
    apply hsum.mono' hc.abs.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by simpa using kernelSum_abs cfun (zfun k) x)
  have g := kernelSum_grid cfun (zfun k) (1/128) 8192 (fun i => (hd i).le) (by norm_num)
  rw [Finset.sum_add_distrib] at g
  rw [show (↑(8192:ℕ):ℝ)*(1/128)=64 by norm_num] at g
  have hI := (hc.abs.intervalIntegrable (μ := volume) 0 64).1
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 64),
    setIntegral_union (by exact Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI hh,
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 64)]
  have bound := (add_le_add g (far_bound k)).trans
    (add_le_add_left (add_le_add (kernel_mesh_bound k) (curve_bound k)) _)
  exact bound.trans (by cases k <;> norm_num)

end A079411.KernelNodes
end

-- Hofstadter
section
namespace A079411

def bounded : (n : ℕ) → Fin (n + 1)
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | n + 2 =>
    let u := bounded ((n + 3) / 2)
    let v := bounded u.val
    ⟨n + 2 - v.val, by omega⟩
termination_by n => n
decreasing_by
  all_goals simp_wf
  all_goals omega

def f (n : ℕ) : ℕ := (bounded n).val

theorem f_le (n : ℕ) : f n ≤ n := Nat.le_of_lt_succ (bounded n).isLt

@[simp] theorem f_zero : f 0 = 0 := by rw [f, bounded]
@[simp] theorem f_one : f 1 = 1 := by rw [f, bounded]

theorem recurrence (n : ℕ) (hn : 2 ≤ n) : f n = n - f (f ((n+1)/2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  simpa only [f, Nat.add_assoc] using congrArg Fin.val (bounded.eq_3 k)

theorem increment (n : ℕ) : f n ≤ f (n+1) ∧ f (n+1) ≤ f n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp
    · rw [recurrence 2 (by decide)]
      norm_num
    · have h₁ := f_le ((n+3)/2)
      have h₂ := f_le (f ((n+3)/2))
      have h₃ := f_le ((n+4)/2)
      have h₄ := f_le (f ((n+4)/2))
      have u := ih ((n+3)/2) (by omega)
      have v := ih (f ((n+3)/2)) (by omega)
      rw [recurrence (n+2) (by omega), recurrence (n+2+1) (by omega)]
      change (n+2 - f (f ((n+3)/2)) ≤ n+3 - f (f ((n+4)/2))) ∧ (n+3 - f (f ((n+4)/2)) ≤ n+2 - f (f ((n+3)/2)) + 1)
      by_cases he : (n+4)/2 = (n+3)/2
      · rw [he]
        omega
      · have hs : (n+4)/2 = (n+3)/2 + 1 := by omega
        rcases (show f ((n+4)/2) = f ((n+3)/2) ∨ f ((n+4)/2) = f ((n+3)/2)+1 by rw [hs]; omega) with e | e <;> rw [e] <;> omega

theorem monotone_f : Monotone f := monotone_nat_of_le_succ fun n => (increment n).1

theorem interval_f (x h : ℕ) : f (x + h) ≤ f x + h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Nat.add_assoc]
    have := (increment (x+h)).2
    omega

noncomputable def alpha : ℝ := Real.sqrt 3 - 1
noncomputable def err (n : ℕ) : ℝ := (f n : ℝ) - alpha * n

theorem alpha_sq : alpha ^ 2 = 2 * (1 - alpha) := by
  unfold alpha
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem error_recurrence (n : ℕ) (hn : 2 ≤ n) :
    let m := (n+1)/2
    err n = (1-alpha)*((n:ℝ)-2*m) - alpha * err m - err (f m) := by
  dsimp only
  let m := (n+1)/2
  have hm : m ≤ n := by dsimp [m]; omega
  have hff : f (f m) ≤ n := (f_le _).trans ((f_le _).trans hm)
  change (f n : ℝ) - alpha*n = (1-alpha)*((n:ℝ)-2*m) - alpha * err m - err (f m)
  rw [show f n = n - f (f m) from recurrence n hn, Nat.cast_sub hff]
  unfold err
  linear_combination -(m:ℝ) * alpha_sq

theorem error_double (n : ℕ) (hn : 1 ≤ n) :
    err (2*n) = - alpha * err n - err (f n) := by
  rw [error_recurrence (2*n) (by omega), show (2*n+1)/2 = n by omega]
  push_cast
  ring

end A079411
end

-- Interpolation
section
open MeasureTheory Set

namespace A079411

noncomputable def interpolate (e : ℕ → ℝ) (x : ℝ) : ℝ :=
  let n := ⌊x⌋₊
  let t := x - n
  (1-t)*e n + t*e (n+1)

@[simp] theorem interpolate_at_nat (e : ℕ → ℝ) (n : ℕ) :
    interpolate e n = e n := by simp [interpolate]

theorem measurable_interpolate (e : ℕ → ℝ) : Measurable (interpolate e) := by
  unfold interpolate
  fun_prop

theorem interpolate_le_of_abs_le (e : ℕ → ℝ) {x B : ℝ} (hx : 0 ≤ x)
    (left : |e ⌊x⌋₊| ≤ B) (right : |e (⌊x⌋₊+1)| ≤ B) : |interpolate e x| ≤ B := by
  let t := x - ⌊x⌋₊
  have ht : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hx)
  have ht' : 0 ≤ 1 - t := by dsimp [t]; linarith [Nat.lt_floor_add_one x]
  change |(1-t)*e ⌊x⌋₊ + t*e (⌊x⌋₊+1)| ≤ B
  calc
    _ ≤ |(1-t)*e ⌊x⌋₊| + |t*e (⌊x⌋₊+1)| := abs_add_le _ _
    _ = (1-t)*|e ⌊x⌋₊| + t*|e (⌊x⌋₊+1)| := by simp [abs_mul,abs_of_nonneg ht,abs_of_nonneg ht']
    _ ≤ (1-t)*B + t*B := add_le_add (mul_le_mul_of_nonneg_left left ht') (mul_le_mul_of_nonneg_left right ht)
    _ = B := by ring

theorem interpolated_log_bound (e : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (log_bound : ∀ n : ℕ, 2 ≤ n → |e n / Real.log n| ≤ C)
    (x : ℝ) (hx : 3 ≤ x) : |interpolate e x| ≤ C*(1+Real.log x) := by
  let n := ⌊x⌋₊
  have hpos : 0 < x := by linarith
  have hn : 2 ≤ n := (Nat.le_floor_iff hpos.le).2 (by norm_num; linarith)
  have floorle : (n:ℝ) ≤ x := Nat.floor_le hpos.le
  have point (i : ℕ) (hi : 2 ≤ i) (hit : (i:ℝ) ≤ 2*x) : |e i| ≤ C*(1+Real.log x) := by
    have hip : 1 < (i:ℝ) := by exact_mod_cast (show 1 < i by omega)
    have hlog := Real.log_pos hip
    have h := log_bound i hi
    rw [abs_div, abs_of_pos hlog, div_le_iff₀ hlog] at h
    have hlg := Real.log_le_log (by linarith : 0 < (i:ℝ)) hit
    rw [Real.log_mul (by norm_num) hpos.ne'] at hlg
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) hC)
  apply interpolate_le_of_abs_le e hpos.le
  · exact point n hn (by linarith)
  · apply point (n+1) (by omega)
    push_cast
    linarith

end A079411
end

-- Integrability
section
open MeasureTheory Set

namespace A079411

theorem integrable_moment_of_log_bound (e : ℝ → ℂ) (s : ℂ) (K N : ℝ)
    (hs : 0 < s.re) (hN : 1 ≤ N) (hK : 0 ≤ K) (he : Measurable e)
    (bound : ∀ x ∈ Ioi N, ‖e x‖ ≤ K * (1 + Real.log x)) :
    IntegrableOn (fun x : ℝ => e x * (x:ℂ)^(-s-1)) (Ioi N) := by
  let δ := s.re / 2
  have hd : 0 < δ := by dsimp [δ]; positivity
  have ht : δ - s.re - 1 < -1 := by dsimp [δ]; linarith
  have pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hint := (integrableOn_Ioi_rpow_of_lt ht pos).const_mul (K*(1+δ⁻¹))
  apply hint.mono'
  · exact (he.mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi N) measurableSet_Ioi] with x hx
    have hp : 0 < x := pos.trans hx
    have h1 : 1 ≤ x := hN.trans (le_of_lt hx)
    have hpow : 1 ≤ x ^ δ := Real.one_le_rpow h1 hd.le
    have hl := Real.log_le_rpow_div hp.le hd
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    have hbound : ‖e x‖ ≤ K * (1+δ⁻¹) * x^δ := by
      calc
        _ ≤ K*(1+Real.log x) := bound x hx
        _ ≤ K*(x^δ + x^δ/δ) := mul_le_mul_of_nonneg_left (add_le_add hpow hl) hK
        _ = _ := by ring
    calc
      ‖e x‖ * x ^ (-s.re - 1) ≤ (K * (1 + δ⁻¹) * x^δ) * x ^ (-s.re - 1) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = (K * (1+δ⁻¹)) * x ^ (δ - s.re - 1) := by
        rw [mul_assoc, ← Real.rpow_add hp]
        congr 2
        ring

end A079411
end

-- ScaledIntegral
section
open MeasureTheory Set Complex

namespace A079411

theorem scale_moment (e : ℝ → ℂ) (s : ℂ) (N c : ℝ) (hN : 0 ≤ N) (hc : 0 < c) :
    (∫ x in Ioi N, e (c*x) * (x:ℂ)^(-s-1)) =
    (c:ℂ)^s * ∫ x in Ioi (c*N), e x * (x:ℂ)^(-s-1) := by
  let g := fun x : ℝ => e x * (x:ℂ)^(-s-1)
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have pow_id : (c:ℂ)^s * (c:ℂ) * (c:ℂ)^(-s-1) = 1 := by
    calc
      _ = (c:ℂ)^(s+1) * (c:ℂ)^(-s-1) := by rw [Complex.cpow_add _ _ hc', Complex.cpow_one]
      _ = (c:ℂ)^((s+1)+(-s-1)) := (Complex.cpow_add _ _ hc').symm
      _ = 1 := by rw [show s+1+(-s-1) = 0 by ring, Complex.cpow_zero]
  have eq : (∫ x in Ioi N, e (c*x) * (x:ℂ)^(-s-1)) =
      ∫ x in Ioi N, ((c:ℂ)^s * (c:ℂ)) * g (c*x) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0 ≤ x := hN.trans (le_of_lt hx)
    simp only [g, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hx']
    linear_combination -(e (c*x)*(x:ℂ)^(-s-1)) * pow_id
  rw [eq, integral_const_mul, integral_comp_mul_left_Ioi g N hc, Complex.real_smul, Complex.ofReal_inv]
  dsimp [g]
  field_simp

theorem moment_identity (e : ℝ → ℂ) (s k : ℂ) (N c d : ℝ)
    (hN : 0 ≤ N) (hc : 0 < c) (hc1 : c ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1)
    (root : 1 + k*(c:ℂ)^s + (d:ℂ)^s = 0)
    (hcint : IntegrableOn (fun x : ℝ => e x * (x:ℂ)^(-s-1)) (Ioi (c*N)))
    (hdint : IntegrableOn (fun x : ℝ => e x * (x:ℂ)^(-s-1)) (Ioi (d*N)))
    (hcscale : IntegrableOn (fun x : ℝ => e (c*x) * (x:ℂ)^(-s-1)) (Ioi N))
    (hdscale : IntegrableOn (fun x : ℝ => e (d*x) * (x:ℂ)^(-s-1)) (Ioi N)) :
    (∫ x in Ioi N, (e x + k*e (c*x) + e (d*x)) * (x:ℂ)^(-s-1)) =
      k*(c:ℂ)^s * (∫ x in (c*N)..N, e x * (x:ℂ)^(-s-1)) +
        (d:ℂ)^s * (∫ x in (d*N)..N, e x * (x:ℂ)^(-s-1)) := by
  have cN : c*N ≤ N := mul_le_of_le_one_left hN hc1
  have dN : d*N ≤ N := mul_le_of_le_one_left hN hd1
  have hNint := hcint.mono_set (Ioi_subset_Ioi cN)
  have hadd : IntegrableOn (fun x : ℝ => e x*(x:ℂ)^(-s-1) + k*(e (c*x)*(x:ℂ)^(-s-1))) (Ioi N) :=
    hNint.add (hcscale.const_mul k)
  simp_rw [add_mul, mul_assoc k]
  rw [integral_add hadd hdscale, integral_add hNint (hcscale.const_mul k), integral_const_mul,
    scale_moment e s N c hN hc, scale_moment e s N d hN hd,
    ← intervalIntegral.integral_Ioi_sub_Ioi hcint cN, ← intervalIntegral.integral_Ioi_sub_Ioi hdint dN]
  linear_combination (∫ x in Ioi N, e x * (x:ℂ)^(-s-1)) * root

end A079411
end

-- Tail
section
open MeasureTheory Set

namespace A079411

theorem residual_tail (r : ℝ → ℂ) (s : ℂ) (N A B p : ℝ)
    (hN : 0 < N) (hs : 0 < s.re) (hp : p < s.re)
    (hr : Measurable r) (bound : ∀ x ∈ Ioi N, ‖r x‖ ≤ A+B*x^p) :
    ‖∫ t in Ioi N, r t * (t:ℂ)^(-s-1)‖ ≤
      A*N^(-s.re)/s.re + B*N^(p-s.re)/(s.re-p) := by
  have he : -s.re-1 < -1 := by linarith
  have he' : p-s.re-1 < -1 := by linarith
  have i1 := (integrableOn_Ioi_rpow_of_lt he hN).const_mul A
  have i2 := (integrableOn_Ioi_rpow_of_lt he' hN).const_mul B
  have major : IntegrableOn (fun x : ℝ => A*x^(-s.re-1)+B*x^(p-s.re-1)) (Ioi N) := i1.add i2
  have ae : ∀ᵐ t ∂volume.restrict (Ioi N), ‖r t*(t:ℂ)^(-s-1)‖ ≤ A*t^(-s.re-1)+B*t^(p-s.re-1) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi N) measurableSet_Ioi] with t ht
    have hu := hN.trans (mem_Ioi.mp ht)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    calc
      _ ≤ (A+B*t^p)*t^(-s.re-1) := mul_le_mul_of_nonneg_right (bound t ht) (by positivity)
      _ = _ := by rw [add_mul, mul_assoc B, ← Real.rpow_add hu]; congr 3 <;> ring
  have hi : IntegrableOn (fun t : ℝ => r t*(t:ℂ)^(-s-1)) (Ioi N) :=
    major.mono' (hr.mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable ae
  calc
    _ ≤ ∫ t in Ioi N, ‖r t*(t:ℂ)^(-s-1)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi N, A*t^(-s.re-1)+B*t^(p-s.re-1) := integral_mono_ae hi.norm major ae
    _ = _ := by
      rw [integral_add i1 i2,integral_const_mul,integral_const_mul,integral_Ioi_rpow_of_lt he hN,
        integral_Ioi_rpow_of_lt he' hN,show -s.re-1+1 = -s.re by ring,show p-s.re-1+1 = p-s.re by ring]
      have hdiff : p-s.re ≠ 0 := sub_ne_zero.mpr hp.ne
      have hdiff' : s.re-p ≠ 0 := sub_ne_zero.mpr hp.ne'
      field_simp [hdiff, hdiff', hs.ne']
      ring

end A079411
end

-- Obstruction
section
open MeasureTheory Set

namespace A079411

noncomputable def signal (x : ℝ) : ℂ := interpolate err x

theorem measurable_signal : Measurable signal :=
  Complex.measurable_ofReal.comp (measurable_interpolate err)

private theorem scaled_integrability (C c N : ℝ) (s : ℂ) (hC : 0 ≤ C)
    (hc : 0 < c) (hc1 : c ≤ 1) (hN : 1 ≤ N) (hcN : 3 ≤ c*N) (hs : 0 < s.re)
    (hyp : ∀ n : ℕ, 2 ≤ n → |err n / Real.log n| ≤ C) :
    IntegrableOn (fun x : ℝ => signal (c*x)*(x:ℂ)^(-s-1)) (Ioi N) := by
  apply integrable_moment_of_log_bound _ _ C N hs hN hC
  · exact measurable_signal.comp (measurable_const.mul measurable_id)
  · intro x hx
    have hx' : 0 < x := by have := mem_Ioi.mp hx; linarith
    have hcx := hcN.trans (mul_le_mul_of_nonneg_left (le_of_lt hx) hc.le)
    have hle : c*x ≤ x := mul_le_of_le_one_left hx'.le hc1
    have H := interpolated_log_bound err C hC hyp (c*x) hcx
    rw [signal, Complex.norm_real, Real.norm_eq_abs]
    exact H.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log (mul_pos hc hx') hle]) hC)

noncomputable def window (s : ℂ) (N c d : ℝ) (k : ℂ) : ℂ :=
  k*(c:ℂ)^s * (∫ x in (c*N)..N, signal x*(x:ℂ)^(-s-1)) +
    (d:ℂ)^s * (∫ x in (d*N)..N, signal x*(x:ℂ)^(-s-1))

theorem unbounded_of_window (s k : ℂ) (N c d A B p : ℝ)
    (hs : 0 < s.re) (hp : p < s.re) (hN : 1 ≤ N)
    (hc : 0 < c) (hc1 : c ≤ 1) (hcN : 3 ≤ c*N)
    (hd : 0 < d) (hd1 : d ≤ 1) (hdN : 3 ≤ d*N)
    (root : 1+k*(c:ℂ)^s+(d:ℂ)^s = 0)
    (residual : ∀ x ∈ Ioi N, ‖signal x + k*signal (c*x) + signal (d*x)‖ ≤ A+B*x^p)
    (lower : A*N^(-s.re)/s.re + B*N^(p-s.re)/(s.re-p) < ‖window s N c d k‖) :
    ¬∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → |err n / Real.log n| ≤ C := by
  rintro ⟨C,H⟩
  have hC := (abs_nonneg _).trans (H 2 (by decide))
  have unscaled (L : ℝ) (hL : 3 ≤ L) :
      IntegrableOn (fun x : ℝ => signal x*(x:ℂ)^(-s-1)) (Ioi L) := by
    simpa only [one_mul] using scaled_integrability C 1 L s hC zero_lt_one le_rfl
      (by linarith) (by simpa using hL) hs H
  have eq := moment_identity signal s k N c d (by linarith) hc hc1 hd hd1 root
    (unscaled _ hcN) (unscaled _ hdN)
    (scaled_integrability C c N s hC hc hc1 hN hcN hs H)
    (scaled_integrability C d N s hC hd hd1 hN hdN hs H)
  have hr : Measurable (fun x => signal x+k*signal (c*x)+signal (d*x)) :=
    (measurable_signal.add (measurable_const.mul (measurable_signal.comp (measurable_const.mul measurable_id)))).add
      (measurable_signal.comp (measurable_const.mul measurable_id))
  have up := residual_tail _ s N A B p (by linarith) hs hp hr residual
  rw [eq] at up
  exact (not_lt_of_ge up) lower

end A079411
end

-- LogMoment
section
open MeasureTheory Set

namespace A079411

private theorem exponential_weight (u : ℝ) (s z : ℂ) :
    (Real.exp u) • (z * ((Real.exp u : ℝ):ℂ)^(-s-1)) = z * Complex.exp (-s*u) := by
  have h := Real.exp_pos u
  rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.ne'),
    ← Complex.ofReal_log h.le, Real.log_exp]
  rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

theorem log_moment (e : ℝ → ℂ) (s : ℂ) (N : ℝ) (hN : 0 < N) :
    (N:ℂ)^s * (∫ x in Ioi N, e x*(x:ℂ)^(-s-1)) =
      ∫ u in Ioi (0:ℝ), e (N*Real.exp u) * Complex.exp (-s*u) := by
  have he := scale_moment e s 1 N (by norm_num) hN
  rw [mul_one] at he
  rw [← he]
  let g := fun x : ℝ => e (N*x)*(x:ℂ)^(-s-1)
  have cs := integral_comp_exp_Ioi g 0
  rw [Real.exp_zero] at cs
  change (∫ x in Ioi 1, g x) = _
  rw [← cs]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  exact exponential_weight u s (e (N*Real.exp u))

end A079411
end

-- IntervalPropagation
section
namespace A079411

theorem alpha_pos : 0 < alpha := by
  unfold alpha
  nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem alpha_lt_one : alpha < 1 := by
  unfold alpha
  nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem interval_transport (x h : ℕ) (hx : 2 ≤ x) :
    let u := (x+1)/2
    let v := (x+h+1)/2
    |err (x+h)-err x| ≤ 1-alpha + alpha*|err v-err u| + |err (f v)-err (f u)| := by
  dsimp only
  let u := (x+1)/2
  let v := (x+h+1)/2
  have hz : -1 ≤ ((x+h:ℕ):ℤ)-2*v - ((x:ℤ)-2*u) ∧
        ((x+h:ℕ):ℤ)-2*v - ((x:ℤ)-2*u) ≤ 1 := by dsimp [u,v]; omega
  have hz' : (-1:ℝ) ≤ ((x+h:ℕ):ℝ)-2*v - ((x:ℝ)-2*u) ∧
        ((x+h:ℕ):ℝ)-2*v - ((x:ℝ)-2*u) ≤ 1 := by exact_mod_cast hz
  have heq : err (x+h) - err x =
      (1-alpha)*(((x+h:ℕ):ℝ)-2*v - ((x:ℝ)-2*u)) -
      alpha*(err v-err u) - (err (f v) - err (f u)) := by
    rw [error_recurrence (x+h) (by omega), error_recurrence x hx]
    dsimp only [u,v]
    ring
  rw [heq]
  have hround := mul_le_mul_of_nonneg_left (abs_le.mpr hz') (sub_nonneg.mpr alpha_lt_one.le)
  rw [mul_one] at hround
  calc
    _ ≤ |(1-alpha)*(((x+h:ℕ):ℝ)-2*v - ((x:ℝ)-2*u)) - alpha*(err v-err u)| + |err (f v) - err (f u)| := abs_sub _ _
    _ ≤ (|(1-alpha)*(((x+h:ℕ):ℝ)-2*v - ((x:ℝ)-2*u))| + |alpha*(err v-err u)|) + _ :=
      add_le_add_left (abs_sub _ _) _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr alpha_lt_one.le), abs_of_pos alpha_pos]
      exact add_le_add_left (add_le_add_left hround _) _

theorem interval_holder (K : ℕ) (b C D : ℝ) (hb : 0 ≤ b) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (small : ∀ h ≤ K, ∀ x, |err (x+h)-err x| ≤ C*(h:ℝ)^b+D)
    (edge : ∀ h, K < h → ∀ x < 2, |err (x+h)-err x| ≤ C*(h:ℝ)^b+D)
    (numeric : ∀ h : ℕ, K < h → let u : ℝ := ↑((h+1)/2);
      1-alpha + alpha*(C*u^b+D) + (C*(alpha*u+C*u^b+D)^b + D) ≤ C*(h:ℝ)^b+D) :
    ∀ h x : ℕ, |err (x+h)-err x| ≤ C*(h:ℝ)^b+D := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h IH =>
    intro x
    by_cases sm : h ≤ K
    · exact small h sm x
    have large : K < h := by omega
    by_cases ex : x < 2
    · exact edge h large x ex
    let u := (x+1)/2
    let v := (x+h+1)/2
    let k := v-u
    let m := f v - f u
    let t := (h+1)/2
    have uv : u ≤ v := by dsimp [u,v]; omega
    have uv' := monotone_f uv
    have uk : u+k=v := by dsimp [k]; omega
    have vm : f u+m=f v := by dsimp [m]; omega
    have kt : k ≤ t := by dsimp [k,u,v,t]; omega
    have th : t < h := by dsimp [t]; omega
    have mk : m ≤ k := by have hh := interval_f u k; rw [uk] at hh; dsimp [m]; omega
    have bd1 := IH k (kt.trans_lt th) u
    have bd2 := IH m ((mk.trans kt).trans_lt th) (f u)
    rw [uk] at bd1
    rw [vm] at bd2
    have ktr : (k:ℝ) ≤ t := by exact_mod_cast kt
    have bd1' := bd1.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity : 0 ≤ (k:ℝ)) ktr hb) hC) D)
    have km : (m:ℝ) ≤ alpha*(t:ℝ)+C*(t:ℝ)^b+D := by
      have ur : (u:ℝ)+(k:ℝ)=v := by exact_mod_cast uk
      have vr : (f u:ℝ)+(m:ℝ)=f v := by exact_mod_cast vm
      have H := (abs_le.mp bd1').2
      unfold err at H
      rw [← ur] at H
      linarith [mul_le_mul_of_nonneg_left ktr alpha_pos.le]
    have bd2' := bd2.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity : 0 ≤ (m:ℝ)) km hb) hC) D)
    have T := interval_transport x h (by omega)
    calc
      _ ≤ 1-alpha + alpha*|err v-err u| + |err (f v)-err (f u)| := T
      _ ≤ 1-alpha + alpha*(C*(t:ℝ)^b+D) + (C*(alpha*(t:ℝ)+C*(t:ℝ)^b+D)^b+D) :=
        add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left bd1' alpha_pos.le) _) bd2'
      _ ≤ _ := numeric h large

end A079411
end

-- ScalarPropagation
section
namespace A079411

noncomputable def exponent : ℝ := 129/200

private theorem raised (x : ℝ) (hx : 0 ≤ x) : (x^exponent)^200 = x^129 := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num [exponent]

theorem upper_rational_power (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (cert : x^129 ≤ y^200) : x^exponent ≤ y := by
  contrapose! cert
  rw [← raised x hx]
  exact pow_lt_pow_left₀ cert hy (by decide)

theorem lower_rational_power (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (cert : y^200 ≤ x^129) : y ≤ x^exponent := by
  contrapose! cert
  rw [← raised x hx]
  exact pow_lt_pow_left₀ cert (Real.rpow_nonneg hx _) (by decide)

theorem alpha_scalar_bounds : (732:ℝ)/1000 ≤ alpha ∧ alpha ≤ 733/1000 := by
  unfold alpha
  constructor <;> nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

private theorem basic_powers :
    ((500003:ℝ)/1000000)^exponent ≤ 6395/10000 ∧
    ((37072:ℝ)/100000)^exponent ≤ 5273/10000 ∧
    2625 ≤ (200000:ℝ)^exponent ∧ (200000:ℝ)^exponent ≤ 2626 := by
  refine ⟨upper_rational_power _ _ (by norm_num) (by norm_num) (by norm_num),
          upper_rational_power _ _ (by norm_num) (by norm_num) (by norm_num),
          lower_rational_power _ _ (by norm_num) (by norm_num) (by norm_num),
          upper_rational_power _ _ (by norm_num) (by norm_num) (by norm_num)⟩

private theorem growth (h : ℝ) (hh : 200000 ≤ h) : 2625 ≤ h^exponent ∧ h^exponent ≤ (1313/100000)*h := by
  obtain ⟨_,_,lo,hi⟩ := basic_powers
  have hp : 0 ≤ exponent := by norm_num [exponent]
  constructor
  · exact lo.trans (Real.rpow_le_rpow (by norm_num) hh hp)
  · let v := h/200000
    have h1 : 1 ≤ v := by dsimp [v]; linarith
    have hv : 0 ≤ v := by linarith
    have hle : v^exponent ≤ v := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1 (show exponent ≤ 1 by norm_num [exponent])
    have eq : h=200000*v := by dsimp [v]; ring
    calc
      h^exponent = (200000:ℝ)^exponent * v^exponent := by conv_lhs => rw [eq, Real.mul_rpow (by norm_num) hv]
      _ ≤ 2626*v := mul_le_mul hi hle (by positivity) (by norm_num)
      _ = _ := by dsimp [v]; ring

theorem scalar_step (h u C D : ℝ) (hh : 200000 ≤ h) (hu : 0 ≤ u) (hub : u ≤ (h+1)/2)
    (hc : 0 ≤ C) (hC : C ≤ 1/2) (hd : 0 ≤ D) (hD : D ≤ 3)
    (budget : 1-alpha+alpha*D ≤ 10*C) :
    1-alpha+alpha*(C*u^exponent+D)+ (C*(alpha*u+C*u^exponent+D)^exponent+D) ≤ C*h^exponent+D := by
  obtain ⟨vpow,wpow,_,_⟩ := basic_powers
  obtain ⟨flo,cap⟩ := growth h hh
  obtain ⟨alo,ahi⟩ := alpha_scalar_bounds
  have h0 : 0 ≤ h := by linarith
  have hp : 0 ≤ exponent := by norm_num [exponent]
  have uz : u ≤ 500003/1000000*h := by linarith
  have up := Real.rpow_le_rpow hu uz hp
  rw [Real.mul_rpow (by norm_num) h0] at up
  have ucap := up.trans (mul_le_mul_of_nonneg_right vpow (Real.rpow_nonneg h0 _))
  have wi : alpha*u+C*u^exponent+D ≤ 37072/100000*h := by
    have au := mul_le_mul ahi uz hu (by norm_num)
    have cu := mul_le_mul hC ucap (Real.rpow_nonneg hu _) (by norm_num)
    linarith
  have al0 : 0 ≤ alpha := by linarith
  have w0 : 0 ≤ alpha*u+C*u^exponent+D := by positivity
  have wupper := Real.rpow_le_rpow w0 wi hp
  rw [Real.mul_rpow (by norm_num) h0] at wupper
  have wcap := wupper.trans (mul_le_mul_of_nonneg_right wpow (Real.rpow_nonneg h0 _))
  have uu := mul_le_mul ahi ucap (Real.rpow_nonneg hu _) (by norm_num)
  nlinarith only [budget, mul_le_mul_of_nonneg_left uu hc, mul_le_mul_of_nonneg_left wcap hc,
    mul_le_mul_of_nonneg_left flo hc, hc]

end A079411
end

-- Propagation
section
namespace A079411

theorem origin_bound
    (f : ℕ → ℕ) (E : ℕ → ℝ) (a b c q : ℝ) (N K : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hE : ∀ n, E n = (f n : ℝ) - a * n) (hf : ∀ n, f n ≤ n)
    (hN : 2 ≤ K) (hK : 2*N ≤ K)
    (cut : ∀ n : ℕ, K < n → (N:ℝ) ≤ q*(↑((n+1)/2:ℕ):ℝ))
    (base : ∀ n, N ≤ n → n ≤ K → |E n| ≤ c * (n:ℝ)^b)
    (lower : ∀ t : ℕ, N ≤ t → q*(t:ℝ) ≤ a*t - c*(t:ℝ)^b)
    (step : ∀ n : ℕ, K < n →
      |E n| ≤ 1-a + a * |E ((n+1)/2)| + |E (f ((n+1)/2))|)
    (numerical : ∀ n : ℕ, K < n →
      let u : ℝ := ↑((n+1)/2)
      1-a + a*c*u^b + c*(a*u+c*u^b)^b ≤ c*(n:ℝ)^b) :
    ∀ n, N ≤ n → |E n| ≤ c * (n:ℝ)^b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ng
    by_cases small : n ≤ K
    · exact base n ng small
    have big : K < n := by omega
    let t := (n+1)/2
    have ht : t < n := by dsimp [t]; omega
    have tN : N ≤ t := by dsimp [t]; omega
    have t3r : (N:ℝ) ≤ q*(t:ℝ) := cut n big
    have bd := ih t ht tN
    have el := (abs_le.mp bd).1
    have eu := (abs_le.mp bd).2
    rw [hE] at el eu
    have floor_bound := lower t tN
    have fNreal : (N:ℝ) ≤ (f t:ℝ) := by linarith
    have fN : N ≤ f t := by exact_mod_cast fNreal
    have bd2 := ih (f t) (lt_of_le_of_lt (hf t) ht) fN
    have fu : (f t:ℝ) ≤ a*t + c*(t:ℝ)^b := by linarith
    have hpow := Real.rpow_le_rpow (show 0 ≤ (f t:ℝ) by positivity) fu hb
    calc
      |E n| ≤ 1-a + a*|E t| + |E (f t)| := step n big
      _ ≤ 1-a + a*(c*(t:ℝ)^b) + c*(a*t+c*(t:ℝ)^b)^b := by
        exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left bd ha) _) (bd2.trans (mul_le_mul_of_nonneg_left hpow hc))
      _ ≤ c*(n:ℝ)^b := by simpa only [mul_assoc] using numerical n big

end A079411
end

-- InterpolatedResidual
section
namespace A079411

theorem affine_cell (e : ℕ → ℝ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interpolate e ((n:ℝ)+t) = (1-t)*e n+t*e (n+1) := by
  rcases lt_or_eq_of_le ht' with hlt | rfl
  · have he : ⌊(n:ℝ)+t⌋₊ = n := Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith, by linarith⟩
    simp [interpolate, he]
  · simpa only [Nat.cast_succ, sub_self, zero_mul, one_mul, zero_add] using interpolate_at_nat e (n+1)

noncomputable def realF := interpolate (fun n => (f n : ℝ))

theorem compose_affine (e : ℕ → ℝ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interpolate e (realF ((n:ℝ)+t)) = (1-t)*e (f n)+t*e (f (n+1)) := by
  have h := increment n
  rw [realF, affine_cell _ _ _ ht ht']
  rcases (show f (n+1)=f n ∨ f (n+1)=f n+1 by omega) with he | he
  · rw [he, show (1-t)*(f n:ℝ)+t*(f n:ℝ)=(f n:ℝ) by ring, interpolate_at_nat]
    ring
  · rw [he, Nat.cast_add, Nat.cast_one, show (1-t)*(f n:ℝ)+t*((f n:ℝ)+1)=(f n:ℝ)+t by ring, affine_cell _ _ _ ht ht']

theorem realF_sub (x : ℝ) : interpolate err x = realF x-alpha*x := by
  simp only [interpolate, realF, err, Nat.cast_add, Nat.cast_one]
  ring

private theorem abs_affine_half (a b c : ℝ) (j : |2*b-a-c| ≤ 1) (t : ℝ) (ht : 0 ≤ t) (hm : t ≤ 1/2) :
    |(1-2*t)*a+2*t*b-((1-t)*a+t*c)| ≤ 1/2 := by
  rw [show (1-2*t)*a+2*t*b-((1-t)*a+t*c)=t*(2*b-a-c) by ring, abs_mul, abs_of_nonneg ht]
  have := mul_le_mul_of_nonneg_left j ht
  linarith

theorem doubled_cell_error (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |interpolate err (2*((k:ℝ)+t)) - ((1-t)*err (2*k)+t*err (2*k+2))| ≤ 1/2 := by
  have dj : |2*err (2*k+1)-err (2*k)-err (2*k+2)| ≤ 1 := by
    obtain ⟨h1,h2⟩ := increment (2*k)
    obtain ⟨h3,h4⟩ := increment (2*k+1)
    rw [show 2*k+1+1=2*k+2 by omega] at h3 h4
    have h : |2*(f (2*k+1):ℤ) - (f (2*k):ℤ) - (f (2*k+2):ℤ)| ≤ 1 := abs_le.mpr (by constructor <;> omega)
    have hr : |2*(f (2*k+1):ℝ) - (f (2*k):ℝ) - (f (2*k+2):ℝ)| ≤ 1 := by exact_mod_cast h
    convert hr using 2 <;> simp only [err, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] <;> ring
  by_cases hhalf : t ≤ 1/2
  · rw [show 2*((k:ℝ)+t)=(↑(2*k:ℕ):ℝ)+2*t by push_cast; ring,
        affine_cell _ _ _ (by linarith) (by linarith)]
    exact abs_affine_half _ _ _ dj t ht hhalf
  · have dt : 0 ≤ 2*t-1 := by linarith
    have du : 2*t-1 ≤ 1 := by linarith
    rw [show 2*((k:ℝ)+t)=(↑(2*k+1:ℕ):ℝ)+(2*t-1) by push_cast; ring,
        affine_cell _ _ _ dt du]
    have e := abs_affine_half (err (2*k+2)) (err (2*k+1)) (err (2*k))
      (by convert dj using 2 <;> ring) (1-t) (by linarith) (by linarith)
    convert e using 2 <;> ring

theorem doubled_defect (x : ℝ) (hx : 1 ≤ x) :
    |interpolate err (2*x) + alpha*interpolate err x + interpolate err (realF x)| ≤ 1/2 := by
  let n := ⌊x⌋₊
  let t := x-(n:ℝ)
  have hpos : 0 ≤ x := by linarith
  have hn : 1 ≤ n := (Nat.le_floor_iff hpos).mpr (by simpa using hx)
  have hu : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hpos)
  have hu' : t ≤ 1 := by dsimp [t,n]; linarith [Nat.lt_floor_add_one x]
  have xx : (n:ℝ)+t=x := by dsimp [t]; ring
  have errF := compose_affine err n t hu hu'
  have interp := affine_cell err n t hu hu'
  have bound := doubled_cell_error n t hu hu'
  rw [xx] at errF interp bound
  rw [errF, interp]
  rw [error_double _ hn, show 2*n+2=2*(n+1) by ring, error_double (n+1) (by omega)] at bound
  convert bound using 2 <;> ring

theorem residual_from_modulus (x b C D : ℝ) (hx : 1 ≤ x)
    (modulus : |interpolate err (alpha*x)-interpolate err (realF x)| ≤ C*|alpha*x-realF x|^b+D) :
    |interpolate err (2*x)+alpha*interpolate err x+interpolate err (alpha*x)| ≤
      (1/2+D)+C*|interpolate err x|^b := by
  have h := doubled_defect x hx
  have d : |alpha*x-realF x| = |interpolate err x| := by rw [realF_sub, abs_sub_comm]
  rw [d] at modulus
  have tri := abs_add_le (interpolate err (2*x)+alpha*interpolate err x+interpolate err (realF x))
    (interpolate err (alpha*x)-interpolate err (realF x))
  rw [show interpolate err (2*x)+alpha*interpolate err x+interpolate err (realF x)+
      (interpolate err (alpha*x)-interpolate err (realF x)) =
      interpolate err (2*x)+alpha*interpolate err x+interpolate err (alpha*x) by ring] at tri
  linarith

end A079411
end

-- HolderInterpolation
section
namespace A079411

private theorem triple_bound (a b c x y z P Q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : |x| ≤ P) (hy : |y| ≤ Q) (hz : |z| ≤ P) :
    |a*x + b*y + c*z| ≤ (a+c)*P+b*Q := by
  calc
    _ ≤ |a*x+b*y|+|c*z| := abs_add_le _ _
    _ ≤ (|a*x|+|b*y|)+|c*z| := add_le_add_left (abs_add_le _ _) _
    _ = a*|x|+b*|y|+c*|z| := by simp [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hc]
    _ ≤ a*P+b*Q+c*P := by gcongr
    _ = _ := by ring

private theorem holder_average (C D p a b x y : ℝ) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a*(C*x^p+D)+b*(C*y^p+D) ≤ C*(a*x+b*y)^p+D := by
  have hh := (Real.concaveOn_rpow hp hp1).2 (x := x) (y := y) hx hy ha hb hs
  simp only [smul_eq_mul] at hh
  nlinarith only [mul_le_mul_of_nonneg_left hh hC, congrArg (fun z => z*D) hs]

theorem holder_between (e : ℕ → ℝ) (C D p : ℝ) (hC : 0 ≤ C) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (integer_bound : ∀ i j : ℕ, i ≤ j → |e j-e i| ≤ C*((j:ℝ)-i)^p+D)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    |interpolate e y-interpolate e x| ≤ C*(y-x)^p+D := by
  let n := ⌊x⌋₊
  let m := ⌊y⌋₊
  let u := x-(n:ℝ)
  let v := y-(m:ℝ)
  let g : ℝ := (m:ℝ)-n
  have nm : n ≤ m := Nat.floor_mono hxy
  have ug : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le hx)
  have vg : 0 ≤ v := sub_nonneg.mpr (Nat.floor_le (hx.trans hxy))
  have ul : u < 1 := by dsimp [u,n]; linarith [Nat.lt_floor_add_one x]
  have vl : v < 1 := by dsimp [v,m]; linarith [Nat.lt_floor_add_one y]
  have gg : 0 ≤ g := sub_nonneg.mpr (by exact_mod_cast nm)
  have diff : y-x=g+v-u := by dsimp [g,u,v]; ring
  have e0 : |e m-e n| ≤ C*g^p+D := integer_bound n m nm
  have e1 : |e (m+1)-e (n+1)| ≤ C*g^p+D := by
    have w := integer_bound (n+1) (m+1) (by omega)
    simpa [g] using w
  change |(1-v)*e m+v*e (m+1)-((1-u)*e n+u*e (n+1))| ≤ _
  by_cases huv : u ≤ v
  · have mid : |e (m+1)-e n| ≤ C*(g+1)^p+D := by
      have w := integer_bound n (m+1) (by omega)
      convert w using 3 <;> dsimp [g] <;> push_cast <;> ring
    have T := triple_bound (1-v) (v-u) u _ _ _ _ _ (by linarith) (by linarith) ug e0 mid e1
    have A := holder_average C D p (1-v+u) (v-u) g (g+1) hC hp hp1 (by linarith) (by linarith) (by ring) gg (by linarith)
    rw [show y-x=(1-v+u)*g+(v-u)*(g+1) by rw [diff]; ring,
        show (1-v)*e m+v*e (m+1)-((1-u)*e n+u*e (n+1)) =
          (1-v)*(e m-e n)+(v-u)*(e (m+1)-e n)+u*(e (m+1)-e (n+1)) by ring]
    exact T.trans A
  · have lt : n < m := by
      by_contra! H
      have E : n=m := by omega
      change ¬ x-(n:ℝ) ≤ y-(m:ℝ) at huv
      rw [E] at huv
      linarith
    have gl : 0 ≤ g-1 := by
      dsimp [g]
      have H : (n:ℝ)+1 ≤ m := by exact_mod_cast lt
      linarith
    have mid : |e m-e (n+1)| ≤ C*(g-1)^p+D := by
      have w := integer_bound (n+1) m lt
      convert w using 3 <;> dsimp [g] <;> push_cast <;> ring
    have T := triple_bound (1-u) (u-v) v _ _ _ _ _ (by linarith) (by linarith) vg e0 mid e1
    have A := holder_average C D p (1-u+v) (u-v) g (g-1) hC hp hp1 (by linarith) (by linarith) (by ring) gg gl
    rw [show y-x=(1-u+v)*g+(u-v)*(g-1) by rw [diff]; ring,
        show (1-v)*e m+v*e (m+1)-((1-u)*e n+u*e (n+1)) =
          (1-u)*(e m-e n)+(u-v)*(e m-e (n+1))+v*(e (m+1)-e (n+1)) by ring]
    exact T.trans A

end A079411
end

-- DiscrepancyBounds
section
namespace A079411

def originBase : Prop := ∀ n : ℕ, 200000 ≤ n → n ≤ 600004 →
  |err n| ≤ (32/1000)*(n:ℝ)^exponent

def incrementBase : Prop := ∀ h ≤ 200000, ∀ x : ℕ,
  |err (x+h)-err x| ≤ (1/2)*(h:ℝ)^exponent+3

theorem origin_from_small_base (base : originBase) {n : ℕ} (hn : 200000 ≤ n) :
    |err n| ≤ (32/1000)*(n:ℝ)^exponent := by
  have hα := alpha_scalar_bounds
  have ep : 0 ≤ exponent := by norm_num [exponent]
  apply origin_bound f err alpha exponent (32/1000) (7/10) 200000 600004 alpha_pos.le ep
    (by norm_num) (fun _ => rfl) f_le (by decide) (by decide) _ base _ _ _ n hn
  · intro t ht
    have h : 300000 ≤ (t+1)/2 := by omega
    have H : (300000:ℝ) ≤ (↑((t+1)/2:ℕ):ℝ) := by exact_mod_cast h
    linarith
  · intro t ht
    have h1 : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
    have h := Real.rpow_le_rpow_of_exponent_le h1 (show exponent ≤ 1 by norm_num [exponent])
    rw [Real.rpow_one] at h
    nlinarith [mul_le_mul_of_nonneg_right hα.1 (by positivity : 0 ≤ (t:ℝ))]
  · intro t ht
    let m := (t+1)/2
    have round : |(t:ℝ)-2*m| ≤ 1 := by
      have z : |(t:ℤ)-2*m| ≤ 1 := abs_le.mpr (by dsimp [m]; constructor <;> omega)
      exact_mod_cast z
    have equ := error_recurrence t (by omega : 2 ≤ t)
    change err t = (1-alpha)*((t:ℝ)-2*m) - alpha*err m - err (f m) at equ
    rw [equ]
    calc
      _ ≤ |(1-alpha)*((t:ℝ)-2*m)-alpha*err m| + |err (f m)| := abs_sub _ _
      _ ≤ (|(1-alpha)*((t:ℝ)-2*m)|+|alpha*err m|)+|err (f m)| := add_le_add_left (abs_sub _ _) _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr alpha_lt_one.le), abs_of_pos alpha_pos]
        have w := mul_le_mul_of_nonneg_left round (sub_nonneg.mpr alpha_lt_one.le)
        rw [mul_one] at w
        exact add_le_add_left (add_le_add_left w _) _
  · intro t ht
    have hh : (200000:ℝ) ≤ t := by exact_mod_cast (show 200000 ≤ t by omega)
    have hc : (↑((t+1)/2:ℕ):ℝ) ≤ ((t:ℝ)+1)/2 := by
      have h : 2*((t+1)/2) ≤ t+1 := by omega
      have H : (2:ℝ)*(↑((t+1)/2:ℕ):ℝ) ≤ t+1 := by exact_mod_cast h
      linarith
    simpa only [mul_zero, add_zero, mul_assoc] using scalar_step t (↑((t+1)/2:ℕ):ℝ) (32/1000) 0 hh
      (by positivity) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)

theorem origin_forever (base : originBase) {n : ℕ} (hn : 350000 ≤ n) :
    |err n| ≤ (32/1000)*(n:ℝ)^exponent :=
  origin_from_small_base base (by omega)

theorem increments_forever (base : originBase) (table : incrementBase) (h x : ℕ) :
    |err (x+h)-err x| ≤ (1/2)*(h:ℝ)^exponent+3 := by
  apply interval_holder 200000 exponent (1/2) 3 (by norm_num [exponent]) (by norm_num) (by decide) table _ _ h x
  · intro h hh x hx
    have h1 : 1 ≤ (h:ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
    have p0 : 0 ≤ exponent := by norm_num [exponent]
    have h2 : (2:ℝ)^exponent ≤ 2 := by simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) (show exponent ≤ 1 by norm_num [exponent])
    have inc : ((h:ℝ)+1)^exponent ≤ 2*(h:ℝ)^exponent := by
      have e := Real.rpow_le_rpow (show 0 ≤ (h:ℝ)+1 by positivity) (show (h:ℝ)+1 ≤ 2*h by linarith) p0
      rw [Real.mul_rpow (by norm_num) (by positivity)] at e
      exact e.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    interval_cases x
    · have hh' := origin_from_small_base base (show 200000 ≤ h by omega)
      simp only [Nat.zero_add, err, f_zero, Nat.cast_zero, mul_zero, sub_zero] at *
      nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ (h:ℝ)) exponent]
    · have hh' := origin_from_small_base base (show 200000 ≤ 1+h by omega)
      have on : |err 1| ≤ 1 := by simp [err, abs_of_nonneg (sub_nonneg.mpr alpha_lt_one.le)]; linarith [alpha_pos]
      have tri := abs_sub (err (1+h)) (err 1)
      rw [Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)] at hh'
      nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ (h:ℝ)) exponent]
  · intro t ht
    have hh : (200000:ℝ) ≤ t := by exact_mod_cast (show 200000 ≤ t by omega)
    have hc : (↑((t+1)/2:ℕ):ℝ) ≤ ((t:ℝ)+1)/2 := by
      have h : 2*((t+1)/2) ≤ t+1 := by omega
      have H : (2:ℝ)*(↑((t+1)/2:ℕ):ℝ) ≤ t+1 := by exact_mod_cast h
      linarith
    have hα := alpha_scalar_bounds
    exact scalar_step t _ (1/2) 3 hh (by positivity) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)

end A079411
end

-- RealBounds
section
namespace A079411

theorem real_origin (base : originBase) (x : ℝ) (hx : 350000 ≤ x) :
    |interpolate err x| ≤ (32/1000)*x^exponent := by
  let n := ⌊x⌋₊
  let t := x-(n:ℝ)
  have hp : 0 ≤ exponent := by norm_num [exponent]
  have hp1 : exponent ≤ 1 := by norm_num [exponent]
  have xp : 0 ≤ x := by linarith
  have hn : 350000 ≤ n := (Nat.le_floor_iff xp).mpr (by simpa using hx)
  have ht : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le xp)
  have ht' : 0 ≤ 1-t := by dsimp [t,n]; linarith [Nat.lt_floor_add_one x]
  have h1 := origin_forever base hn
  have h2 := origin_forever base (show 350000 ≤ n+1 by omega)
  have J := (Real.concaveOn_rpow hp hp1).2 (x := (n:ℝ)) (y := (↑(n+1:ℕ):ℝ))
    (show 0 ≤ (n:ℝ) by positivity) (show 0 ≤ (↑(n+1:ℕ):ℝ) by positivity) ht' ht (by ring)
  simp only [smul_eq_mul] at J
  have mix : (1-t)*(n:ℝ)+t*(↑(n+1:ℕ):ℝ)=x := by dsimp [t]; push_cast; ring
  rw [mix] at J
  change |(1-t)*err n+t*err (n+1)| ≤ _
  calc
    _ ≤ |(1-t)*err n|+|t*err (n+1)| := abs_add_le _ _
    _ = (1-t)*|err n|+t*|err (n+1)| := by rw [abs_mul,abs_mul,abs_of_nonneg ht',abs_of_nonneg ht]
    _ ≤ (1-t)*((32/1000)*(n:ℝ)^exponent)+t*((32/1000)*(↑(n+1:ℕ):ℝ)^exponent) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ht') (mul_le_mul_of_nonneg_left h2 ht)
    _ ≤ _ := by linarith

theorem real_increments (base : originBase) (table : incrementBase) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |interpolate err y-interpolate err x| ≤ (1/2)*|y-x|^exponent+3 := by
  have step (i j : ℕ) (h : i ≤ j) : |err j-err i| ≤ (1/2)*((j:ℝ)-i)^exponent+3 := by
    have H := increments_forever base table (j-i) i
    simpa only [Nat.add_sub_of_le h,Nat.cast_sub h] using H
  have p0 : 0 ≤ exponent := by norm_num [exponent]
  have p1 : exponent ≤ 1 := by norm_num [exponent]
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact holder_between err (1/2) 3 exponent (by norm_num) p0 p1 step x y hx h
  · rw [abs_sub_comm (interpolate err y), abs_sub_comm y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact holder_between err (1/2) 3 exponent (by norm_num) p0 p1 step y x hy h

theorem real_residual (base : originBase) (table : incrementBase) (y : ℝ) (hy : 500000 ≤ y) :
    |interpolate err (2*y)+alpha*interpolate err y+interpolate err (alpha*y)| ≤
        7/2 + (1/2)*((32/1000)*y^exponent)^exponent := by
  have yp : 0 ≤ y := by linarith
  have Fpos : 0 ≤ realF y := by
    unfold realF interpolate
    have t0 := Nat.floor_le yp
    have t1 := Nat.lt_floor_add_one y
    have h1 : 0 ≤ y-(⌊y⌋₊:ℝ) := by linarith
    have h2 : 0 ≤ 1-(y-(⌊y⌋₊:ℝ)) := by linarith
    positivity
  have hold := real_increments base table (realF y) (alpha*y) Fpos (mul_nonneg alpha_pos.le yp)
  have V := residual_from_modulus y exponent (1/2) 3 (by linarith) hold
  have o := real_origin base y (by linarith)
  have up := Real.rpow_le_rpow (abs_nonneg _) o (show 0 ≤ exponent by norm_num [exponent])
  linarith

end A079411
end

-- NormalizedWindow
section
open MeasureTheory Set

namespace A079411

noncomputable def horizon : ℝ := 1000000

noncomputable def residue (u : ℝ) : ℝ :=
  let t := horizon*Real.exp u
  interpolate err t + alpha*interpolate err (t/2) + interpolate err (alpha*t/2)

theorem measurable_residue : Measurable residue := by
  unfold residue
  have t : Measurable (fun u : ℝ => horizon*Real.exp u) := measurable_const.mul Real.continuous_exp.measurable
  exact ((measurable_interpolate err).comp t).add (measurable_const.mul ((measurable_interpolate err).comp (t.div_const 2))) |>.add ((measurable_interpolate err).comp ((measurable_const.mul t).div_const 2))

noncomputable def growthConstant : ℝ := 1/2*((32/1000)*(horizon/2)^exponent)^exponent

theorem growth_upper : growthConstant ≤ 1276/100 := by
  have h := upper_rational_power 500000 4741 (by norm_num) (by norm_num) (by norm_num)
  have h' := upper_rational_power ((32/1000)*4741) (2*1276/100) (by norm_num) (by norm_num) (by norm_num)
  have H := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (32/1000)*(500000:ℝ)^exponent) (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 32/1000)) (show 0 ≤ exponent by norm_num [exponent])
  norm_num only [growthConstant, horizon, show (1000000:ℝ)/2=500000 by norm_num]
  linarith

theorem log_residue_bound (base : originBase) (table : incrementBase) (u : ℝ) (hu : 0 ≤ u) :
    |residue u| ≤ 7/2+growthConstant*Real.exp (exponent^2*u) := by
  have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  have pos := Real.exp_pos u
  let y := (horizon/2)*Real.exp u
  have hy : 500000 ≤ y := by dsimp [y,horizon]; linarith
  have H := real_residual base table y hy
  have t1 : 2*y=horizon*Real.exp u := by dsimp [y]; ring
  have t2 : alpha*y=alpha*(horizon*Real.exp u)/2 := by dsimp [y]; ring
  have t3 : horizon*Real.exp u/2=y := by dsimp [y]; ring
  simp only [residue, t1, t2, t3] at H ⊢
  refine H.trans_eq ?_
  have hh : 0 ≤ horizon/2 := by norm_num [horizon]
  rw [show y=(horizon/2)*Real.exp u from rfl, Real.mul_rpow hh pos.le, ← mul_assoc (32/1000),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul pos.le]
  rw [← Real.exp_mul]
  unfold growthConstant
  rw [show u*(exponent*exponent)=exponent^2*u by ring]
  ring

noncomputable def normalizedWindow (s : ℂ) : ℂ :=
  (horizon:ℂ)^s * window s horizon (1/2) (alpha/2) (alpha:ℂ)

theorem normalizedWindow_eq_log (s : ℂ) (hs : 0 < s.re) (C : ℝ)
    (logBound : ∀ n : ℕ, 2 ≤ n → |err n / Real.log n| ≤ C)
    (root : 1+(alpha:ℂ)*((1/2:ℝ):ℂ)^s+((alpha/2:ℝ):ℂ)^s=0) :
    normalizedWindow s = ∫ u in Ioi (0:ℝ), ((residue u:ℝ):ℂ)*Complex.exp (-s*u) := by
  have hα := alpha_scalar_bounds
  have hC := (abs_nonneg _).trans (logBound 2 (by decide))
  have hp : 0 < horizon := by norm_num [horizon]
  have hN : 1 ≤ horizon := by norm_num [horizon]
  have hyp (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hl : 3 ≤ c*horizon) :
      IntegrableOn (fun x : ℝ => signal (c*x)*(x:ℂ)^(-s-1)) (Ioi horizon) := by
    apply integrable_moment_of_log_bound _ _ C horizon hs hN hC
    · exact measurable_signal.comp (measurable_const.mul measurable_id)
    · intro x hx
      have xp := hp.trans (mem_Ioi.mp hx)
      have hcx := hl.trans (mul_le_mul_of_nonneg_left (le_of_lt hx) hc.le)
      rw [signal, Complex.norm_real, Real.norm_eq_abs]
      exact (interpolated_log_bound err C hC logBound _ hcx).trans
        (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log (mul_pos hc xp) (mul_le_of_le_one_left xp.le hc1)]) hC)
  have orig (L : ℝ) (hL : 3 ≤ L) : IntegrableOn (fun x : ℝ => signal x*(x:ℂ)^(-s-1)) (Ioi L) := by
    apply integrable_moment_of_log_bound _ _ C L hs (by linarith) hC measurable_signal
    intro x hx
    rw [signal, Complex.norm_real, Real.norm_eq_abs]
    exact interpolated_log_bound err C hC logBound x (hL.trans (le_of_lt hx))
  have ccut : 3 ≤ 1/2*horizon := by norm_num [horizon]
  have dcut : 3 ≤ alpha/2*horizon := by dsimp [horizon]; linarith
  have id := moment_identity signal s (alpha:ℂ) horizon (1/2) (alpha/2) hp.le
    (by norm_num) (by norm_num) (by linarith) (by linarith) root
    (orig _ ccut) (orig _ dcut) (hyp _ (by norm_num) (by norm_num) ccut) (hyp _ (by linarith) (by linarith) dcut)
  rw [normalizedWindow,window, ← id, log_moment _ _ _ hp]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  simp only [residue, signal, Complex.ofReal_add, Complex.ofReal_mul]
  congr 3 <;> ring

end A079411
end

-- RootTail
section
open MeasureTheory Set
namespace A079411
open OMA.A079411.CenterCert
open KernelNodes

theorem exp_close (s w : ℂ) (u : ℝ) (hu : 0 ≤ u) (hs : 1/2 ≤ s.re) (hw : 1/2 ≤ w.re) :
    ‖Complex.exp (-s*u)-Complex.exp (-w*u)‖ ≤ Real.exp (-(1/2)*u) * (u*‖s-w‖) := by
  have h (z : ℂ) (hz : 1/2 ≤ z.re) : (-z*(u:ℂ)).re ≤ -(1/2)*u := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hz) hu
  have hd := (convex_halfSpace_re_le (-(1/2)*u)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (C := Real.exp (-(1/2)*u)) (fun z hz => by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hz)
    (h w hw) (h s hs)
  have eq : -s*(u:ℂ) - -w*(u:ℂ) = -(s-w)*u := by ring
  rw [eq,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu] at hd
  simpa [mul_comm] using hd

theorem center_re_bound (i : Fin 3) : 51/100 ≤ (compactCenter i).re := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl|rfl|rfl <;> norm_num [OMA.A079411.center]

theorem zfun_is_center (k : Bool) (i : Fin 3) :
    zfun k i = (if k then (exponent^2:ℝ) else 0)-compactCenter i := by
  have h (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h i with rfl|rfl|rfl <;> cases k <;> apply Complex.ext <;>
    norm_num [zfun,arg,rates,shiftQ,entry,val,exponent,OMA.A079411.center,Complex.mul_re,Complex.mul_im]

theorem true_kernel_error (s : Fin 3 → ℂ)
    (near : ∀ i, ‖s i-compactCenter i‖ ≤ 1/100000)
    (rebound : ∀ i, 1/2 ≤ (s i).re) (u : ℝ) (hu : 0 ≤ u) :
    |kernelSum cfun (fun i => -s i) u - kernelSum cfun (zfun false) u| ≤
      (9/10000000) * Real.exp (-(1/2)*u)*u := by
  unfold kernelSum
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => show
      ‖cfun i*Complex.exp (-s i*u)-cfun i*Complex.exp (zfun false i*u)‖ ≤
      (3/100)*(Real.exp (-(1/2)*u)*(u*(1/100000))) by
    simp only [zfun_is_center, Bool.false_eq_true, if_false, Complex.ofReal_zero, zero_sub, ← mul_sub, norm_mul]
    have p := exp_close (s i) (compactCenter i) u hu (rebound i) (by linarith [center_re_bound i])
    exact mul_le_mul (norm_cfun i) (p.trans (by gcongr; exact near i)) (norm_nonneg _) (by norm_num))
  apply sum.trans
  simp [Fin.sum_univ_three]
  ring_nf
  apply le_refl

end A079411
end

-- Weighted
section
open MeasureTheory Set

namespace A079411

theorem combine_real_tests {ι : Type*} [Fintype ι] (μ : Measure ℝ)
    (r : ℝ → ℝ) (K : ι → ℝ → ℂ) (w v : ι → ℝ)
    (hI : ∀ i, Integrable (fun t => (r t : ℂ) * K i t) μ) :
    (∑ i, (w i * (∫ t, (r t:ℂ)*K i t ∂μ).re + v i * (∫ t, (r t:ℂ)*K i t ∂μ).im)) =
      ∫ t, r t * (∑ i, (w i * (K i t).re + v i * (K i t).im)) ∂μ := by
  classical
  simp_rw [Finset.mul_sum, mul_add (r _)]
  have re (i : ι) : Integrable (fun t => r t * (w i * (K i t).re)) μ := by
    simpa only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_left_comm] using ((hI i).re.const_mul (w i))
  have im (i : ι) : Integrable (fun t => r t * (v i * (K i t).im)) μ := by
    simpa only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      mul_left_comm] using ((hI i).im.const_mul (v i))
  rw [integral_finsetSum (f := fun i t => r t * (w i * (K i t).re) + r t * (v i * (K i t).im)) Finset.univ (fun i _ => (re i).add (im i))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_add (re i) (im i), ← RCLike.re_to_complex, ← RCLike.im_to_complex, ← integral_re (hI i), ← integral_im (hI i)]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero]
  simp_rw [mul_left_comm (r _) (w i),mul_left_comm (r _) (v i)]
  rw [integral_const_mul, integral_const_mul]

end A079411
end

-- TestFunctional
section
open MeasureTheory Set
namespace A079411
open OMA.A079411.CenterCert KernelNodes

theorem root_equation (s : ℂ) (h : 1+(alpha:ℂ)*(2:ℂ)^(-s)+((alpha/2:ℝ):ℂ)^s=0) :
    1+(alpha:ℂ)*((1/2:ℝ):ℂ)^s+((alpha/2:ℝ):ℂ)^s=0 := by
  rw [show ((1/2:ℝ):ℂ) = ((2:ℝ):ℂ)⁻¹ by norm_num, Complex.inv_cpow_ofReal_nonneg (by norm_num), ←Complex.cpow_neg]
  norm_cast at *

noncomputable def functional (s : Fin 3 → ℂ) := (∑ i, cfun i * normalizedWindow (s i)).re

theorem functional_eq (base : originBase) (table : incrementBase) (s : Fin 3 → ℂ)
    (rebound : ∀ i, 1/2 ≤ (s i).re) (C : ℝ)
    (logBound : ∀ n : ℕ, 2 ≤ n → |err n / Real.log n| ≤ C)
    (root : ∀ i, 1+(alpha:ℂ)*(2:ℂ)^(-s i)+((alpha/2:ℝ):ℂ)^(s i)=0) :
    functional s = ∫ u in Ioi (0:ℝ), residue u * kernelSum cfun (fun i => -s i) u := by
  let K := fun i (t : ℝ) => Complex.exp (-s i*t)
  have hI (i : Fin 3) : IntegrableOn (fun u => (residue u:ℂ)*K i u) (Ioi (0:ℝ)) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : (-2/25:ℝ)<0) 0).const_mul (17:ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      apply Measurable.mul (Complex.continuous_ofReal.measurable.comp measurable_residue)
      exact Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.continuous_ofReal.measurable)
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with u hu
    have eu : 1 ≤ Real.exp (exponent^2*u) := Real.one_le_exp (mul_nonneg (sq_nonneg _) (le_of_lt hu))
    have hR := log_residue_bound base table u (le_of_lt hu)
    have hg := mul_le_mul_of_nonneg_right growth_upper (Real.exp_pos (exponent^2*u)).le
    have br : |residue u| ≤ 17*Real.exp (exponent^2*u) := by linarith
    simp only [K,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,Complex.mul_re,
      Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    calc
      _ ≤ (17*Real.exp (exponent^2*u))*Real.exp (-(s i).re*u) := by gcongr
      _ = 17*Real.exp ((exponent^2-(s i).re)*u) := by rw [sub_mul,sub_eq_add_neg,Real.exp_add,neg_mul];ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hu)
        have h := rebound i
        norm_num [exponent];linarith
  have heq (i : Fin 3) := normalizedWindow_eq_log (s i) (by linarith [rebound i]) C logBound (root_equation _ (root i))
  have comb := combine_real_tests (volume.restrict (Ioi 0)) residue K (fun i => (cfun i).re) (fun i => -(cfun i).im) hI
  simp only [functional, kernelSum, Complex.re_sum, Complex.mul_re,heq]
  simpa only [K, neg_mul,sub_eq_add_neg] using comb

end A079411
end

-- WindowTail
section
open MeasureTheory Set
namespace A079411
open OMA.A079411.CenterCert KernelNodes

private theorem center_shift (u : ℝ) :
    Real.exp (exponent^2*u) * kernelSum cfun (zfun false) u = kernelSum cfun (zfun true) u := by
  have hi (i : Fin 3) : zfun true i = (exponent^2:ℝ) + zfun false i := by
    simp only [zfun_is_center, Bool.false_eq_true, Bool.true_eq, if_false, if_true, Complex.ofReal_zero, zero_sub]
    ring
  unfold kernelSum
  rw [←Complex.re_ofReal_mul, Finset.mul_sum]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro i _
  rw [hi,add_mul,Complex.exp_add,←Complex.ofReal_mul,Complex.ofReal_exp]
  ring

private theorem kernel_center_int (k : Bool) :
    IntegrableOn (fun u => |kernelSum cfun (zfun k) u|) (Ioi (0:ℝ)) := by
  have hc : Continuous (kernelSum cfun (zfun k)) := continuous_iff_continuousAt.mpr
    (fun x => (kernelSum_deriv _ _ x).continuousAt)
  have hi (i : Fin 3) : IntegrableOn (fun x => ‖cfun i‖*Real.exp ((zfun k i).re*x)) (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi ((red k i).trans_lt (by norm_num)) 0).const_mul _
  apply (integrable_finsetSum Finset.univ (fun i _ => hi i)).mono' hc.abs.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by simpa using kernelSum_abs cfun (zfun k) x)

theorem residue_coarse (base : originBase) (table : incrementBase) {u : ℝ} (hu : 0 ≤ u) :
    |residue u| ≤ 17*Real.exp (exponent^2*u) := by
  have e := Real.one_le_exp (show 0 ≤ exponent^2*u by positivity)
  have ha := mul_le_mul_of_nonneg_right growth_upper (Real.exp_pos (exponent^2*u)).le
  linarith [log_residue_bound base table u hu]

theorem tail_error_majorant (base : originBase) (table : incrementBase)
    (s : Fin 3 → ℂ) (near : ∀ i, ‖s i-compactCenter i‖ ≤ 1/100000)
    (rebound : ∀ i, 1/2 ≤ (s i).re) {u : ℝ} (hu : 0 ≤ u) :
    |residue u| * |kernelSum cfun (fun i => -s i) u-kernelSum cfun (zfun false) u| ≤
      (3825/10000000)*Real.exp ((-1/25)*u) := by
  have h := mul_le_mul (residue_coarse base table hu) (true_kernel_error s near rebound u hu)
    (abs_nonneg _) (by positivity)
  have t : u ≤ 25*Real.exp ((1/25)*u) := by linarith [Real.add_one_le_exp ((1/25)*u)]
  apply h.trans
  calc
    _ ≤ 17*Real.exp (exponent^2*u)*((9/10000000)*Real.exp (-(1/2)*u)*(25*Real.exp ((1/25)*u))) := by gcongr
    _ = (3825/10000000)*Real.exp ((exponent^2-1/2+1/25)*u) := by
      rw [show (exponent^2-1/2+1/25)*u=exponent^2*u+(-(1/2)*u)+(1/25)*u by ring, Real.exp_add,Real.exp_add];ring
    _ ≤ _ := by gcongr <;> norm_num [exponent]

private theorem full_majorant (base : originBase) (table : incrementBase)
    (s : Fin 3 → ℂ) (near : ∀ i, ‖s i-compactCenter i‖ ≤ 1/100000)
    (rebound : ∀ i, 1/2 ≤ (s i).re) {u : ℝ} (hu : 0 ≤ u) :
    |residue u * kernelSum cfun (fun i => -s i) u| ≤
    ((7/2)*|kernelSum cfun (zfun false) u| + (1276/100)*|kernelSum cfun (zfun true) u|) +
      (3825/10000000)*Real.exp ((-1/25)*u) := by
  have hR := log_residue_bound base table u hu
  have hg := mul_le_mul_of_nonneg_right growth_upper (Real.exp_pos (exponent^2*u)).le
  have h := mul_le_mul_of_nonneg_right (hR.trans (add_le_add (le_refl _) hg)) (abs_nonneg (kernelSum cfun (zfun false) u))
  have hs := congrArg abs (center_shift u)
  rw [abs_mul,abs_of_pos (Real.exp_pos _)] at hs
  rw [add_mul,mul_assoc,hs] at h
  have err := tail_error_majorant base table s near rebound hu
  have t := mul_le_mul_of_nonneg_left (abs_sub_le (kernelSum cfun (fun i => -s i) u) (kernelSum cfun (zfun false) u) 0) (abs_nonneg (residue u))
  rw [sub_zero,sub_zero,mul_add] at t
  rw [abs_mul]
  linarith

theorem integral_tail_upper (base : originBase) (table : incrementBase)
    (s : Fin 3 → ℂ) (near : ∀ i, ‖s i-compactCenter i‖ ≤ 1/100000)
    (rebound : ∀ i, 1/2 ≤ (s i).re) :
    |∫ u in Ioi (0:ℝ), residue u * kernelSum cfun (fun i => -s i) u| ≤ 95/100 := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hf := (kernel_center_int false).const_mul (7/2:ℝ)
  have ht := (kernel_center_int true).const_mul (1276/100:ℝ)
  have hd := (integrableOn_exp_mul_Ioi (by norm_num : (-1/25:ℝ) < 0) 0).const_mul (3825/10000000:ℝ)
  have a := (hf.add ht).add hd
  have cmp := ae_restrict_mem (μ := (volume:Measure ℝ)) (s := Ioi (0:ℝ)) measurableSet_Ioi
  have hi := a.mono' (f := fun u => residue u * kernelSum cfun (fun i => -s i) u)
    (measurable_residue.mul (continuous_iff_continuousAt.mpr (fun x => (kernelSum_deriv cfun (fun i => -s i) x).continuousAt)).measurable).aestronglyMeasurable
    (cmp.mono (fun u hu => by simpa only [Real.norm_eq_abs, Pi.add_apply] using full_majorant base table s near rebound (le_of_lt hu)))
  have bound := integral_mono_ae hi.norm a (cmp.mono (fun u hu => by simpa only [Real.norm_eq_abs, Pi.add_apply] using full_majorant base table s near rebound (le_of_lt hu)))
  have h := (norm_integral_le_integral_norm _).trans bound
  simp only [Pi.add_apply] at h
  have hft : IntegrableOn (fun u => (7/2)*|kernelSum cfun (zfun false) u| + (1276/100)*|kernelSum cfun (zfun true) u|) (Ioi (0:ℝ)) := hf.add ht
  rw [integral_add hft hd,integral_add hf ht,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : (-1/25:ℝ)<0) 0] at h
  have x := kernel_center_Ioi false
  have y := kernel_center_Ioi true
  norm_num only [Bool.false_eq_true, Bool.true_eq, if_true, if_false, mul_zero,Real.exp_zero,Real.norm_eq_abs] at x y h
  linarith

end A079411
end

-- EndpointRound
section
namespace OMA.A079411.CenterCert

def roundRat (q : ℚ) : ℚ := (⌊q*10^15⌋ : ℚ)/10^15

def roundPair (p : Pair) : Pair := (roundRat p.1, roundRat p.2)

theorem roundRat_error (q : ℚ) : |q-roundRat q| ≤ 1/10^15 := by
  have h₁ := Int.floor_le (q*(10:ℚ)^15)
  have h₂ := Int.lt_floor_add_one (q*(10:ℚ)^15)
  apply abs_le.mpr
  unfold roundRat
  generalize (⌊q*10^15⌋ : ℚ) = a at *
  norm_num at h₁ h₂ ⊢
  constructor <;> linarith

theorem roundPair_error (p : Pair) : ‖val p-val (roundPair p)‖ ≤ 2/10^15 := by
  have h := diff_le p (roundPair p) (2/10^15) (by
    change |p.1-roundRat p.1| + |p.2-roundRat p.2| ≤ _
    linarith [roundRat_error p.1,roundRat_error p.2])
  push_cast at h
  exact h

def logApprox (x : ℚ) : ℚ := roundRat (logSum (1-x) 80)

theorem logApprox_error (x : ℚ) (h₁ : 366026/1000000 ≤ x) (h₂ : x ≤ 1) :
    |(logApprox x:ℝ)+Real.log (x:ℝ)| ≤ 2/10^15 := by
  let y : ℚ := 1-x
  have hy : 0 ≤ (y:ℝ) := by exact_mod_cast (show 0 ≤ y by dsimp [y]; linarith)
  have hy' : (y:ℝ) ≤ 64/100 := by
    have : y ≤ 64/100 := by dsimp [y]; linarith
    have hh : (y:ℝ) ≤ ((64/100:ℚ):ℝ) := Rat.cast_le.mpr this
    push_cast at hh
    exact hh
  have ht := Real.abs_log_sub_add_sum_range_le (x := (y:ℝ))
    (by rw [abs_of_nonneg hy];linarith) 80
  rw [←cast_logSum,abs_of_nonneg hy,show 1-(y:ℝ)=(x:ℝ) by dsimp [y];push_cast;ring] at ht
  have hp : (y:ℝ)^81 ≤ (64/100:ℝ)^81 := pow_le_pow_left₀ hy hy' _
  have he : (y:ℝ)^81/(1-(y:ℝ)) ≤ 1/10^15 := by
    apply (div_le_iff₀ (by linarith)).mpr
    norm_num at hp ⊢
    linarith
  have hr : |(logSum y 80:ℝ)-(logApprox x:ℝ)| ≤ 1/10^15 := by
    have hh : ((|logSum y 80-roundRat (logSum y 80)|:ℚ):ℝ) ≤ ((1/10^15:ℚ):ℝ) := Rat.cast_le.mpr (roundRat_error _)
    push_cast at hh
    exact hh
  rw [show 1-(y:ℝ)=(x:ℝ) by dsimp [y];push_cast;ring] at he
  have h3 := abs_le.mp (ht.trans he)
  have h4 := abs_le.mp hr
  exact abs_le.mpr ⟨by linarith [h3.1,h4.2],by linarith [h3.2,h4.1]⟩

theorem endpoint_log_bounds (x : ℚ) (h₁ : 366026/1000000 ≤ x) (h₂ : x ≤ 1) :
    0 ≤ -Real.log (x:ℝ) ∧ -Real.log (x:ℝ) ≤ 101/100 := by
  have ha := alpha_bounds
  have hx : (366026/1000000:ℝ) ≤ x := by
    have hh : ((366026/1000000:ℚ):ℝ) ≤ (x:ℝ) := Rat.cast_le.mpr h₁
    push_cast at hh
    exact hh
  have hx' : (x:ℝ) ≤ 1 := by exact_mod_cast h₂
  have hl := Real.log_le_log (show 0 < alpha/2 by linarith [ha.1]) (show alpha/2 ≤ x by linarith [ha.2])
  have hv := (abs_le.mp v_bounds).1
  norm_num [qv] at hv
  constructor
  · exact neg_nonneg.mpr (Real.log_nonpos (by linarith) hx')
  · linarith

def sqRound (p : Pair) : ℕ → Pair
  | 0 => p
  | n+1 => let v := sqRound p n; roundPair (mul v v)

theorem sqRound_error (X : ℂ) (p : Pair) (n : ℕ) (hn : n ≤ 6)
    (he : ‖X-val p‖ ≤ 1/10^12) (hm : ∀ i < n, ‖X^(2^i)‖ ≤ 3) :
    ‖X^(2^n)-val (sqRound p n)‖ ≤ (8:ℝ)^n/10^12 := by
  induction n with
  | zero => simpa [sqRound] using he
  | succ n ih =>
    let U := X ^ (2^n)
    let V := val (sqRound p n)
    have hu : ‖U‖ ≤ 3 := hm n (by omega)
    have hi : ‖U-V‖ ≤ (8:ℝ)^n/10^12 := ih (by omega) (fun i h => hm i (by omega))
    have he' : (8:ℝ)^n ≤ 8^5 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hv : ‖V‖ ≤ 4 := by
      have ht := norm_add_le (U-V) (-U)
      rw [show U-V+-U = -V by ring, norm_neg,norm_neg] at ht
      norm_num at he'
      linarith
    have hs : ‖U^2-V^2‖ ≤ (8:ℝ)^n/10^12*7 := by
      rw [show U^2-V^2=(U-V)*(U+V) by ring,norm_mul]
      exact mul_le_mul hi (by linarith [norm_add_le U V]) (norm_nonneg _) (by positivity)
    have hr := roundPair_error (mul (sqRound p n) (sqRound p n))
    rw [val_mul,←sq] at hr
    have ht := tri (U^2) (V^2) (val (sqRound p (n+1)))
    have hl : 1 ≤ (8:ℝ)^n := one_le_pow₀ (by norm_num)
    change ‖V^2-val (sqRound p (n+1))‖ ≤ _ at hr
    rw [pow_succ (2:ℕ),pow_mul,pow_succ (8:ℝ)]
    change ‖U^2-val (sqRound p (n+1))‖ ≤ _
    linarith

end OMA.A079411.CenterCert
end

-- EndpointWeights
section
namespace OMA.A079411.CenterCert

def weightArg (s : Pair) (x : ℚ) : Pair := scale (logApprox x / 64) (add s (1,0))

def weightApprox (s : Pair) (x : ℚ) : Pair :=
  sqRound (roundPair (expSum (weightArg s x) 17)) 6

private theorem unit_exp_lip {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp z-Complex.exp w‖ ≤ 3*‖z-w‖ := by
  apply (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
  · intro v hv
    rw [Complex.norm_exp]
    have hh : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hv
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm v).trans hh)).trans Real.exp_one_lt_three.le
  · simpa [Metric.mem_closedBall] using hw
  · simpa [Metric.mem_closedBall] using hz

private theorem exp_round_error {a : Pair} (ha : ‖val a‖ ≤ 1) :
    ‖Complex.exp (val a)-val (roundPair (expSum a 17))‖ ≤ 2/10^14 := by
  have hb := Complex.exp_bound ha (by decide : 0 < 17)
  have h : ‖Complex.exp (val a)-val (expSum a 17)‖ ≤ 1/10^14 := by
    rw [val_expSum]
    refine hb.trans ?_
    have hh : ‖val a‖ ^ 17 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha
    norm_num [Nat.factorial] at *;linarith
  linarith [roundPair_error (expSum a 17),
    tri (Complex.exp (val a)) (val (expSum a 17)) (val (roundPair (expSum a 17)))]

private theorem val_one : val (1,0) = 1 := by apply Complex.ext <;> simp [val]

theorem weightApprox_sound (s : Pair) (x : ℚ) (h₁ : 366026/1000000 ≤ x) (h₂ : x ≤ 1)
    (h₃ : 0 ≤ (val s).re) (h₄ : (val s).re ≤ 7/10) (h₅ : ‖val s+1‖ ≤ 61) :
    ‖((x:ℝ):ℂ)^(-val s-1) - val (weightApprox s x)‖ ≤ 1/10^6 := by
  let L : ℝ := -Real.log (x:ℝ)
  let q : ℝ := (logApprox x:ℝ)
  let W := val s + 1
  let Z : ℂ := ((L/64:ℝ):ℂ)*W
  let a := weightArg s x
  have ⟨hl,hl'⟩ := endpoint_log_bounds x h₁ h₂
  have hq : |q-L| ≤ 2/10^15 := by simpa [q,L,sub_neg_eq_add] using logApprox_error x h₁ h₂
  have hq' : |q| ≤ 102/100 := by
    change 0 ≤ L at hl
    change L ≤ 101/100 at hl'
    have hh := abs_le.mp hq
    apply abs_le.mpr
    constructor <;> linarith [hh.1,hh.2]
  have hcast (t : ℚ) : (t:ℂ)=((t:ℝ):ℂ) := by exact_mod_cast (rfl : t=t)
  have ha : val a = ((q/64:ℝ):ℂ)*W := by
    dsimp [a,weightArg];rw [val_scale,val_add,val_one,hcast];push_cast;rfl
  have hZ : ‖Z‖ ≤ 1 := by
    change ‖((L/64:ℝ):ℂ)*W‖ ≤ 1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by dsimp [L];positivity)]
    have hh := mul_le_mul (show L/64 ≤ (101/100:ℝ)/64 by dsimp [L];linarith) h₅ (norm_nonneg _) (by norm_num)
    exact hh.trans (by norm_num)
  have hav : ‖val a‖ ≤ 1 := by
    rw [ha,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 64)]
    have hh := mul_le_mul (show |q|/64 ≤ (102/100:ℝ)/64 by linarith) h₅ (norm_nonneg _) (by norm_num)
    exact hh.trans (by norm_num)
  have hd : ‖Z-val a‖ ≤ 2/10^15 := by
    rw [ha, show Z-((q/64:ℝ):ℂ)*W=(((L-q)/64:ℝ):ℂ)*W by dsimp [Z];push_cast;ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 64),abs_sub_comm]
    have hh := mul_le_mul (show |q-L|/64 ≤ (2/10^15:ℝ)/64 by linarith) h₅ (norm_nonneg _) (by norm_num)
    exact hh.trans (by norm_num)
  have hinit : ‖Complex.exp Z-val (roundPair (expSum a 17))‖ ≤ 1/10^12 := by
    have hh := unit_exp_lip hZ hav
    linarith [exp_round_error hav,tri (Complex.exp Z) (Complex.exp (val a)) (val (roundPair (expSum a 17)))]
  have hm : ∀ i < 6, ‖Complex.exp Z ^ (2^i)‖ ≤ 3 := by
    intro i hi
    rw [←Complex.exp_nat_mul,Complex.norm_exp]
    apply (Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le
    change (((2^i:ℕ):ℂ)*(((L/64:ℝ):ℂ)*(val s+1))).re ≤ 1
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,Complex.one_re]
    have hi' : (2^i:ℕ) ≤ 32 := le_trans (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega : i ≤ 5)) (by decide)
    have hip : ((2^i:ℕ):ℝ) ≤ 32 := by exact_mod_cast hi'
    have hLp : 0 ≤ L/64 := by dsimp [L];positivity
    have hw : 0 ≤ (val s).re+1 := by linarith
    have hh := mul_le_mul (show L/64 ≤ (101/100:ℝ)/64 by dsimp [L];linarith) (show (val s).re+1 ≤ 17/10 by linarith)
      hw (by norm_num)
    exact (mul_le_mul hip hh (mul_nonneg hLp hw) (by norm_num)).trans (by norm_num)
  have hall := sqRound_error (Complex.exp Z) (roundPair (expSum a 17)) 6 (by decide) hinit hm
  have hxq : 0 < x := by linarith
  have hx : 0 < (x:ℝ) := by exact_mod_cast hxq
  have hn : ((x:ℝ):ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hxpow : ((x:ℝ):ℂ)^(-val s-1)=Complex.exp Z ^ (2^6:ℕ) := by
    rw [Complex.cpow_def_of_ne_zero hn,←Complex.ofReal_log hx.le,←Complex.exp_nat_mul]
    congr 1
    dsimp [Z,L,W]; push_cast;ring
  rw [hxpow]
  exact hall.trans (by norm_num)

theorem compact_weightApprox (i : Fin 3) (x : ℚ) (h₁ : 366026/1000000 ≤ x) (h₂ : x ≤ 1) :
    ‖((x:ℝ):ℂ)^(-compactCenter i-1) - val (weightApprox (compactCenterQ i) x)‖ ≤ 1/10^6 := by
  obtain ⟨h3,h4,h5⟩ := compact_center_size i
  exact weightApprox_sound (compactCenterQ i) _ h₁ h₂ h3 h4 h5

end OMA.A079411.CenterCert
end

-- FiniteWeights
section
namespace OMA.A079411.CenterCert

abbrev BlockMoments := Fin 4 → ℕ × ℕ

def risingQ (s : Pair) : Fin 4 → Pair :=
  let a := add s (1,0)
  let b := mul a (add s (2,0))
  let c := mul b (add s (3,0))
  ![(1,0), a, scale (1/2) b, scale (1/6) c]

def sum4Q (w : Fin 4 → Pair) : Pair := add (add (add (w 0) (w 1)) (w 2)) (w 3)

theorem val_sum4Q (w : Fin 4 → Pair) : val (sum4Q w) = ∑ j, val (w j) := by
  simp [sum4Q, val_add, Fin.sum_univ_succ,add_assoc]

theorem val_rising_zero (s : Pair) : val (risingQ s 0) = 1 := by
  apply Complex.ext <;> simp [val,risingQ]

theorem val_rising_one (s : Pair) : val (risingQ s 1) = val s+1 := by
  change val (add s (1,0)) = _;rw [val_add];congr 1; apply Complex.ext <;> norm_num [val]

theorem val_rising_two (s : Pair) : val (risingQ s 2) = (val s+1)*(val s+2)/2 := by
  change val (scale (1/2) (mul (add s (1,0)) (add s (2,0)))) = _
  rw [val_scale,val_mul,val_add,val_add]
  have h (n : ℕ) : val ((n:ℚ),0) = (n:ℂ) := by apply Complex.ext <;> simp [val]
  have h1 : val (1,0)=1 := by simpa using h 1
  have h2 : val (2,0)=2 := by simpa using h 2
  rw [h1,h2];push_cast;ring

theorem val_rising_three (s : Pair) : val (risingQ s 3) = (val s+1)*(val s+2)*(val s+3)/6 := by
  change val (scale (1/6) (mul (mul (add s (1,0)) (add s (2,0))) (add s (3,0)))) = _
  rw [val_scale,val_mul,val_mul,val_add,val_add,val_add]
  have h (n : ℕ) : val ((n:ℚ),0) = (n:ℂ) := by apply Complex.ext <;> simp [val]
  have h1 : val (1,0)=1 := by simpa using h 1
  have h2 : val (2,0)=2 := by simpa using h 2
  have h3 : val (3,0)=3 := by simpa using h 3
  rw [h1,h2,h3];push_cast;ring

def trendRatio (B : ℕ) (j : Fin 4) (d : ℕ) : ℚ := d / (2*1000000*(B:ℚ)^j.val)

def centeredAvg (s : Pair) (B : ℕ) (m : BlockMoments) : Pair := sum4Q fun j =>
  scale (trendRatio B j (m j).1-qa*trendRatio B j (m j).2) (risingQ s j)

def trendAvg (s : Pair) (B : ℕ) (m : BlockMoments) : Pair := sum4Q fun j =>
  scale (trendRatio B j (m j).2) (risingQ s j)

noncomputable def realCenteredAvg (s : Pair) (B : ℕ) (m : BlockMoments) : ℂ :=
  ∑ j, (((((m j).1:ℕ):ℂ)-(alpha:ℂ)*(((m j).2:ℕ):ℂ))/(2*1000000*(B:ℂ)^j.val))*val (risingQ s j)

theorem centeredAvg_error_id (s : Pair) (B : ℕ) (m : BlockMoments) :
    realCenteredAvg s B m - val (centeredAvg s B m) = ((qa:ℂ)-(alpha:ℂ))*val (trendAvg s B m) := by
  rw [centeredAvg,trendAvg,val_sum4Q,val_sum4Q, realCenteredAvg,←Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [val_scale,trendRatio]
  push_cast;ring

def l1 (z : Pair) : ℚ := |z.1|+|z.2|

theorem norm_val (z : Pair) : ‖val z‖ ≤ (l1 z:ℝ) := norm_le_l1 _ _ le_rfl

def blockCoef (i : Fin 3) (left : ℕ) : Pair :=
  if 500000 ≤ left then add (compactCoefA i) (compactCoefB i) else compactCoefB i

noncomputable def realBlockCoef (i : Fin 3) (left : ℕ) : ℂ :=
  if 500000 ≤ left then (alpha:ℂ)*phase (-Real.log 2) (compactCenter i) +
    phase (Real.log (alpha/2)) (compactCenter i)
  else phase (Real.log (alpha/2)) (compactCenter i)

theorem blockCoef_bound (i : Fin 3) (left : ℕ) :
    ‖realBlockCoef i left-val (blockCoef i left)‖ ≤ 33/10^9 := by
  obtain ⟨ha,hb⟩ := compact_coefficient_bounds i
  unfold blockCoef realBlockCoef
  split_ifs
  · rw [val_add, add_sub_add_comm]
    linarith [norm_add_le ((alpha:ℂ)*phase (-Real.log 2) (compactCenter i)-val (compactCoefA i))
      (phase (Real.log (alpha/2)) (compactCenter i)-val (compactCoefB i))]
  · linarith

private theorem alpha_error : ‖(qa:ℂ)-(alpha:ℂ)‖ ≤ 1/10^13 := by
  rw [show (qa:ℂ) = ((qa:ℝ):ℂ) by norm_num [qa],←Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr;norm_num [qa];constructor <;> linarith [alpha_bounds.1,alpha_bounds.2]

theorem centeredAvg_error (s : Pair) (B : ℕ) (m : BlockMoments) :
    ‖realCenteredAvg s B m-val (centeredAvg s B m)‖ ≤ 1/10^13*(l1 (trendAvg s B m):ℝ) := by
  rw [centeredAvg_error_id,norm_mul]
  exact mul_le_mul alpha_error (norm_val _) (norm_nonneg _) (by positivity)

def endpointQ (i : Fin 3) (B : ℕ) : Pair := weightApprox (compactCenterQ i) (B/1000000)

noncomputable def realEndpoint (i : Fin 3) (B : ℕ) : ℂ := ((B:ℂ)/1000000)^(-compactCenter i-1)

theorem endpointQ_error (i : Fin 3) (B : ℕ) (h₁ : 366026 ≤ B) (h₂ : B ≤ 1000000) :
    ‖realEndpoint i B-val (endpointQ i B)‖ ≤ 1/10^6 := by
  have hb : (366026:ℚ) ≤ B := by exact_mod_cast h₁
  have hb' : (B:ℚ) ≤ 1000000 := by exact_mod_cast h₂
  have hh := compact_weightApprox i ((B:ℚ)/1000000) (by linarith) (by linarith)
  push_cast at hh
  exact hh

def blockQ (i : Fin 3) (left B : ℕ) (m : BlockMoments) : Pair :=
  roundPair (mul (mul (blockCoef i left) (endpointQ i B)) (centeredAvg (compactCenterQ i) B m))

noncomputable def realBlock (i : Fin 3) (left B : ℕ) (m : BlockMoments) : ℂ :=
  realBlockCoef i left * realEndpoint i B * realCenteredAvg (compactCenterQ i) B m

def rawError (i : Fin 3) (left B : ℕ) (m : BlockMoments) : ℚ :=
  let c := l1 (blockCoef i left)
  let w := l1 (endpointQ i B)
  let a := l1 (centeredAvg (compactCenterQ i) B m)
  let d := l1 (trendAvg (compactCenterQ i) B m)
  let ec : ℚ := 33/10^9
  let ew : ℚ := 1/10^6
  let ea := 1/10^13*d
  (ec*w+(c+ec)*ew)*a+(c+ec)*(w+ew)*ea+2/10^15

def errorQ (i : Fin 3) (left B : ℕ) (m : BlockMoments) : ℚ :=
  -roundRat (-(rawError i left B m))

theorem le_upward (q : ℚ) : q ≤ -roundRat (-q) := by
  unfold roundRat
  have h := Int.floor_le (-q*(10:ℚ)^15)
  generalize (⌊-q*10^15⌋ : ℚ) = a at *
  norm_num at h ⊢
  linarith

private theorem prod_approx {C W A c w a : ℂ} {ec ew ea lc lw la : ℝ}
    (hc : ‖C-c‖ ≤ ec) (hw : ‖W-w‖ ≤ ew) (ha : ‖A-a‖ ≤ ea)
    (hc' : ‖c‖ ≤ lc) (hw' : ‖w‖ ≤ lw) (ha' : ‖a‖ ≤ la) :
    ‖C*W*A-c*w*a‖ ≤ (ec*lw+(lc+ec)*ew)*la+(lc+ec)*(lw+ew)*ea := by
  have ec0 := (norm_nonneg _).trans hc
  have ew0 := (norm_nonneg _).trans hw
  have lc0 := (norm_nonneg _).trans hc'
  have lw0 := (norm_nonneg _).trans hw'
  have hC : ‖C‖ ≤ lc+ec := by
    have hh := norm_add_le c (C-c);rw [add_sub_cancel] at hh;linarith
  have hW : ‖W‖ ≤ lw+ew := by
    have hh := norm_add_le w (W-w);rw [add_sub_cancel] at hh;linarith
  have hCW : ‖C*W-c*w‖ ≤ ec*lw+(lc+ec)*ew := by
    rw [show C*W-c*w=(C-c)*w+C*(W-w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul hc hw' (norm_nonneg _) ec0)
      (mul_le_mul hC hw (norm_nonneg _) (by positivity))
  rw [show C*W*A-c*w*a=(C*W-c*w)*a+C*W*(A-a) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul]
  exact add_le_add (mul_le_mul hCW ha' (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul hC hW (norm_nonneg _) (by positivity)) ha (norm_nonneg _) (by positivity))

theorem blockQ_error (i : Fin 3) (left B : ℕ) (m : BlockMoments) (h₁ : 366026 ≤ B) (h₂ : B ≤ 1000000) :
    ‖realBlock i left B m - val (blockQ i left B m)‖ ≤ (errorQ i left B m:ℝ) := by
  have h := prod_approx (blockCoef_bound i left) (endpointQ_error i B h₁ h₂)
    (centeredAvg_error (compactCenterQ i) B m) (norm_val _) (norm_val _) (norm_val _)
  let z := mul (mul (blockCoef i left) (endpointQ i B)) (centeredAvg (compactCenterQ i) B m)
  rw [←val_mul,←val_mul] at h
  change ‖realBlock i left B m -val z‖ ≤ _ at h
  have hr := roundPair_error z
  have hh := tri (realBlock i left B m) (val z) (val (blockQ i left B m))
  change ‖val z-val (blockQ i left B m)‖ ≤ _ at hr
  refine (hh.trans (add_le_add h hr)).trans ?_
  have he : (rawError i left B m:ℝ) ≤ (errorQ i left B m:ℝ) := Rat.cast_le.mpr (le_upward _)
  refine le_trans ?_ he
  simp only [rawError]
  push_cast; rfl

end OMA.A079411.CenterCert
end

-- FiniteMoment
section
namespace OMA.A079411.FiniteMoment

structure Totals where
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  deriving DecidableEq

def Totals.zero : Totals := ⟨0,0,0,0,0,0,0,0⟩

def Totals.atIndex (t : Totals) (j : Fin 4) : ℕ × ℕ :=
  match j.val with
  | 0 => (t.f0,t.n0)
  | 1 => (t.f1,t.n1)
  | 2 => (t.f2,t.n2)
  | _ => (t.f3,t.n3)

def Totals.addRow (t : Totals) (v u w : ℕ) : Totals :=
  let w2 := w*w
  let w3 := w2*w
  ⟨t.f0+v,t.f1+v*w,t.f2+v*w2,t.f3+v*w3,
   t.n0+u,t.n1+u*w,t.n2+u*w2,t.n3+u*w3⟩

theorem addRow_index (t : Totals) (v u w : ℕ) (j : Fin 4) :
    (t.addRow v u w).atIndex j = ((t.atIndex j).1+v*w^j.val, (t.atIndex j).2+u*w^j.val) := by
  fin_cases j <;> simp [Totals.addRow, Totals.atIndex, pow_succ]

def cells (f : ℕ → ℕ) (left right : ℕ) : ℕ → Totals × ℕ
  | 0 => (Totals.zero, f left)
  | count+1 =>
    let (a, prev) := cells f left right count
    let n := left+count
    let next := f (n+1)
    (a.addRow (prev+next) (2*n+1) (right-n),next)

theorem cells_last (f : ℕ → ℕ) (l r k : ℕ) : (cells f l r k).2 = f (l+k) := by
  cases k <;> simp [cells, Nat.add_assoc]

theorem cells_spec (f : ℕ → ℕ) (l r k : ℕ) (j : Fin 4) :
    ((cells f l r k).1).atIndex j =
    (∑ n ∈ Finset.Ico l (l+k), (f n+f (n+1))*(r-n)^j.val,
     ∑ n ∈ Finset.Ico l (l+k), (2*n+1)*(r-n)^j.val) := by
  induction k with
  | zero => fin_cases j <;> simp [cells, Totals.zero, Totals.atIndex]
  | succ k ih =>
    rw [show l+(k+1)=l+k+1 by omega, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
    simpa only [cells, addRow_index, ih, cells_last]

def bin (f : ℕ → ℕ) (left right : ℕ) (j : Fin 4) : ℕ × ℕ :=
  ((cells f left right (right-left)).1).atIndex j

theorem bin_correct (f : ℕ → ℕ) (l r : ℕ) (h : l ≤ r) (j : Fin 4) :
    bin f l r j =
    (∑ n ∈ Finset.Ico l r, (f n+f (n+1))*(r-n)^j.val,
     ∑ n ∈ Finset.Ico l r, (2*n+1)*(r-n)^j.val) := by
  simpa only [bin, Nat.add_sub_of_le h] using cells_spec f l r (r-l) j

end OMA.A079411.FiniteMoment
end

-- FiniteBinData
section
namespace OMA.A079411.CenterCert

structure BinRow where
  left : ℕ
  right : ℕ
  totals : FiniteMoment.Totals

private def momentWords : Array ℕ := #[
  0xd8734c0a907f6cb62cbe49c6c6b6e08d98fb,0xd4689f39adbfcc66eff68dc6ac56258d6d13,0xd2c4c76e87916c39f8c9c8e69434db0d2104,0xd7adf8c3f87dac9d95f417e6b578982d51c4,0xd33054920584cc4a7357f3869fcdd4ad4e93,
  0xcb2a6e83c8c06b9f20b69e2660149e4cd34c,0xbbffbab1b31b2a68c8f150e5f4a3944c20a6,0xafa0055628578953fbf142a58431296b216f,0x9fc028c7b8b7a80472ff378509913fea3d7f,0x9646a78745756738a37337c4ba59ac098c37,
  0x8e8b74c3825c0692a46e7ba47b9b6b890bee,0x97f4fb6a3802674fe08963e4b93edc895771,0xada5f41e52f2a901e5a684e54c3d49aa4c3f,0xc1889a82f33e0abed198c565ffb734abddc0,0xd4cd03453ce80c547957bf4693e53f4cf1b8,
  0xe104257109c4ad5db270e566fb3142cdda35,0xe7786e3840e20de95dc9f3e732d7c9ee5bc0,0xf5674b95f711cf1990bef927a58701ef3218,0xfbb0ed087a9bef9b96737f47d5a02c8f9b5c,0x1032036a447f190385561a5e80ef662100956,
  0xf963f133c18a4f7cd73fd667d57ea40fca0c,0xffe835f7ed652ff9bdd26e27f9f35a2fdc6c,0x104475a49e55c5051db81ff081a02ceb026b5,0x1107994da4ced514cdae045e87290ef50c38f,0x113b2dad760ce7197488696c893216fd11d15,
  0x1185bcb49a6f6120705199ee8c1d371717d5e,0x12418245e260692ee16764c490c5f0cf1e6ea,0x13103f4ab173af409c593d8497b7a0212d247,0x141ca2e40779315693b2ee629fc0fd093c87c,0x14d41e2f7dda216644513e10a5ee3e514a604,
  0x15b0247c44b307782944d190ac5354e355be9,0x168555e9e7b35189fce36aceb308189b63513,0x168aa91b231a418b7e9f62f4b4511d6568dab,0x16f77ddaa1543393e5f399bab71ad32d6d394,0x1810f17ca05e71ab181f2dfebf8145af7c3d0,
  0x180a2a1cfd6809ac1f8690d8c0dea00782913,0x17ddfa5240ae8fa819da7568bf2e6e597ea94,0x181db1e259ee87ac780d52c6c04e15717f74c,0x18ec2e3725deb5bd4f85b4c6c664b2d18a96e,0x194c8ce50127e3c5f3a5ca36c9fceb3393126,
  0x1959e19519accbc6d0eee32cca3389ab938e3,0x196d5a8fa8a151c914222ee4cb6acffd96dcc,0x19678c0af3a867c8b05cb4a4cb4da36d96d2a,0x196963346264ebc88b542094cb10cdbf95aea,0x19ef3be7ed2419d310d29c50ce8e431f9ac35,
  0x1a12c25eb33b53d71a5228cad0c16c39a1803,0x19dd6fd65dc793d28820963ccefebda19e36b,0x199d05c8d180d5ccc6e9d152cca739899932b,0x1950da2e12543bc724fef34acaf1bb1b96c57,0x192739a90a673fc374185076c96ae2eb934fd,
  0x18a2ac187b1e5db8d8118afac5bb5e2d8d1ae,0x18642e71858003b345db4ab6c35cf63d871b8,0x1889280012285bb58c4d75a8c3c8559786868,0x192bb6585c7ef9c2dd72c8a8c8a18fd78f8cb,0x19ba4baeb82563ce8795746ecceb2e5198468,
  0x19c77ea04efc57d08fac945ace2fa7819c585,0x1a01bbd8365269d4d28ab990cf789d099e04c,0x1a4a6e51731f69dae3a15bc2d1ab6a73a1f73,0x1a1b7a9f36ff43d7c1edb6a4d106b84ba2a75,0x195d6206ca5b2dc7fd2c5b6acb4c19459894d,
  0x19131977d110d5c1bb56a43cc8d51d3d92780,0x19061381ceee93c0a74b3afcc85acebf911da,0x18620d3ab52005b362e34be6c3a3e38788d4f,0x183e64d9424019b0198bc0bec22d97f984cc3,0x176e617d663d5b9f90ed9638bc81d2e17b991,
  0x16edf111b1e251944c4caf04b7ff839171a3b,0x170981d7c93c7595f17f4718b82f91a3704dc,0x1756afc15343939caac651acbac393637532f,0x173c60627157699a4a552318b9d073d57388f,0x171b53e3b79e919789a8370ab8c53c4d71537,
  0x17417b4f88a5639aaff39170b9ef2357736a0,0x16ea0d3ec0e56193af889904b7955d577042a,0x17412528e8bad99a2bec1e5eb97d1c717210d,0x16eb709136a43794241af0c6b7e4b9b17140e,0x164e3abd8959698742cd95acb32c28796806d,
  0x1656019eabd1d587114c9facb28ad55b64617,0x15f43fb0b2bcff7f95bfeb16b020e4d361201,0x15da4a8f4533eb7c8dc7c17eae883c355c9db,0x157e77a36c1d2d75b3d1cce8ac7e859d5a60c,0x156ed0b660c92b742a2c9410abad9e1f5791b,
  0x1546b45a49341f70e658fdd0aa8756cf557b9,0x14f2f2559572216aa9230c3ea88e19b952747,0x14573135b7cc335d27c59bbca3489e4148036,0x13d8f372267cbb52f8df5bca9f97e9fb40b05,0x13c1865ae6845d4fe5c1eda09dd8c0a33b552,
  0x13ef3b0f5b435353a15984689f44a3d33e6df,0x13b5cb2b5a7bf34f10a13bee9db87d7d3c4b8,0x13cd47e1b4b6b5504b071d349dc19c653ad22,0x14c463a0716e5f65381f5966a59de4df496d5,0x15088970baa5b76b69399c64a849bf375047b,
  0x1527047103bc6d6d99ad3c10a8e7b7695115d,0x1579bc09f2c94f7467a9ba1eab67039155b75,0x15d8041b0459877c3ae7fc88ae567cab5bbec,0x15b5661e456a6579b2f769a0ada283eb5b80f,0x15a299aaeecd2f78175ab1cead03cb235a3a2,
  0x15cebb095a866b7b7a81495eae137d255b524,0x163c20895f81b584b8fdebecb18b73dd61eb8,0x161090c0f155a18216266880b126fc3f63642,0x15917bb8e2b1277707b886d4acce850f5a855,0x153efaa62bd7916ff8f8b9c6aa11000954a00,
  0x153c6ee423a4616f4c5be9c8a989621152950,0x154c77855eabb770c257ec78aa2a130354148,0x15465235831051710a2ab03aaaa2a1db55b53,0x158a27c75f278d75a7121556abca715b5641c,0x15cd2c741478c37b8b0644b6ae31ce8d5bb79,
  0x163525e0152f3983d73510c2b11babbd60e63,0x16a0bcf25b32f58cdcd7c5c6b48215bf67ed3,0x16efdce2e20c2793de7b1a5cb759e4076e213,0x175a58a71676fd9bd564c328b9e4d279720c0,0x17ef524f80dd8da8d231983abf0637817cfa2,
  0x189ad4f3f5e913b6cae127aac41782d386567,0x18f6a72bf5e815bf121ce1f4c78fb43b8ed14,0x1893154349bf15b78aecdf12c52da3a38b6fc,0x18569ff33d0bc7b20d00fb78c2eb8bed86726,0x17b065d8d4716da5050565f0be7f6d7d7f5ff,
  0x16802af0d2cc498be1f1da54b53433bf6d436,0x15508f04977b9b7259b10eeeab8d51c75a08d,0x14b87214aa3a4365387934a4a64061414d897,0x1404a2f41bac25565e862ae6a0d585e9438df,0x13f1b6ae96a637542e0546f09f9bc2733f5e0,
  0x13943d2836687f4be7c45fce9c49982b38b4e,0x137e0bf765e03d4ab167fdf69c1f94ab38b1d,0x12aec93399a40b3a300008629673e3cd2f7b8,0x12867d142e0f1335a3f72e089402460527de6,0x122b5a3b39b5412f0167530c921db46726052,
  0x120a9fbffdebe72c3ee0fc8c90edcbf7229f4,0x10d4c9ee7bdcd31390e963ac88767fd91513b,0xfe12decfeb208fde7fffbcc7f895a89008e9,0xf79ee94fcdf46f55bb042d07c3ab70af959a,0xe900e939e008ee1515a2f3a74a08442eaa54,
  0xde22408221850d3389331fc6f896c2ae105c,0xd92683fe46bf2cc5424a9426ca779d4d98c5,0xd4cd89157034ec697597e6a6a8e9214d584f,0xd64e75005a6bcc8868254426b1c5776d5345,0xc8fe57792d022b77dff9b2e6569bb06cd8d9,
  0xb921075be4f9ea338a5409a5e491e88c06b9,0xa499b9d6529b487be88161e53cfa3f8aafea,0x9643168e8b04e7361d0b92c4b89cbd29850a,0x8db5f249d8aea682254c6244772359290c76,0x9886438439ad474f0cc5e064b4ce28a94bd8,
  0xb9cf23a51f940a10125671a5b62eeecb1efa,0xd43dcaaf46ffec40d30c336687a636ccc5bb,0xde117f7e48ad8d29b8ce2286ecb2946dc58f,0xeeb96afacf61ce87aa6391076aec396ea468,0xf81eae6bac5e6f484f123367b17ca50f3d86,
  0xf78feed6d9f44f58dea3a567c8d9710fa90f,0xfb86d2f1d20c0f929037cea7cdb4592f77f3,0x103eaa567d0d6b048192b45c8137fd8b00c57,0x10bb42747ad8390ef1ba5a9d8549bdab0953a,0x112bc21628732118e5eecbff894211a5120fc,
  0x1272bd3ebcf4b732a78e983b9206c11520116,0x13c1442366f3554ed8fdc8eb9cc43fd73634f,0x14a2ecb4a827a561ec9e05e9a43223df46738,0x15afcaf7564a177883da8a43aca3422956a93,0x164d3f5240f639863dc3b899b23152d16374d,
  0x16bc8909f60f058ed659e161b5121ef3688da,0x171e1b44ba18479808d02497b91b265b72293,0x16d5a9831eea3191ca1940fdb6a920d36d6f0,0x173fa03aa9c97599d61a77adb937f52570bfa,0x17fdb38425c9aba9f3cce091bf5cd4d57cfed,
  0x183ced679a82bfaf3c67d6a9c16d14c781d97,0x1876e768d90c2db48921c875c3a70a2786efa,0x1828037fd6d1e3ae2a6e2231c17970d983ef6,0x17cc011bf49d0ba6ac71a05fbeb30e517e1c6,0x1735f4b6745b159a908bb4cdba712d8b76c13,
  0x16b3f860463fe38f56a90305b6066aab6d644,0x1640ecea5cf07b85cee882e7b27d770566748,0x15dc0d38d39fb17d5a21098baf3882b55f3c4,0x15bfc82d299a837a6a1ea6b9adc93e3d5b618,0x15de4b5d0bcc837ccee68703ae983a275c994,
  0x15efd695ed91dd7ecc0663d1af9d46ff5f3e2,0x15e92e3d653d1b7e301eaff1af5d3e815ed00,0x15d8f6a09df6db7ced33ea17aef53ae95e35e,0x1583a247f3097d762a2e0aa9aca2ff935a742,0x14b6e3991a2d5f6507c02e47a63c1f3b4e3ed,
  0x144899fcc689bf5bcd4f43ada2b1676546713,0x139eae8878ca8d4d81e28a919d6272853ca08,0x1349f2758328f346c386d6f59ae57515371fc,0x122b544177c2b32f3e4560f7925a1c7f2773e,0x1238cf6e1f45e52f26e5c8a9918d31c7228fa,
  0x122099c36900b52dfa01c5c391963fd12434a,0x11a3f5be9871af233f7a69e98d6edee91c029,0x11834de70c3f2d20b12743b18c7887eb195bb,0x1149b423c17b211ba29223358a757a9b15530,0x11257b92ac5cf318f367e8f389a730a51439d,
  0x103a703c6a8b9d05730ff0b9827f5e9d07437,0x1017db2909ecc501fdacba3f80ce4c1501f25,0xff69ae05eb706ff0c7f42197f9dccfeffa3a,0xfd46e33f01400fc781fe5bf7ec35216fe01c,0x102e8800a2106103c0777c05814395c101944,
  0x100b6494224b0f01b4aeda698105e4a10302e,0xf40116cda1ba0f09a7fc10f7aaac72af750a,0xeba878c1c8458e4e7e1d26975e15442ec628,0xe98d9bce8fd02e23fa83eb774fee33ceaaf9,0xe1f5e514d5df4d8163aa179711a8f04e2b82,
  0xee3c12edcde14e7e9c9fa4f76983e2ceae17,0xf025da31c740eeb0163a489783e95c6f0ee2,0xf56f0e1905b5cf18d20bb917a559666f38b2,0xfc22fb5fa9a0cfa1695a1bb7d5db8b0f95b2,0xfd3199b7648b2fc38abac1f7e85dac0fcf98,
  0xf9a08ac00d3aaf7caf1f8557d1e24dafacd9,0xfabb21b1e4fe8f8f831b6857d61745afac5f,0xf35417e709c72eff25ed7db7a7a8014f6cd1,0xeef06d6c3136ae98daca87177b462acefd95,0xea841fee01fc8e325cf51e17527746ceab97,
  0xef62a4dc62042e97cb35bdf7754ad06edccc,0xee0063b79973ae797fe365d76afae1eed739,0xf2e208608b814ee8692c313796c94f8f2680,0xf973928b4e742f6f412bb6b7c56bd58f762e,0x100be06d7546f300a52452c18002de22fedb0,
  0x10a901a61e16150d19716ca7844fe34b06a16,0x1100779f8a463b152042d10b87bde8dd0eac2,0x111b1cd74c71cb18140f0aa1894690e51327c,0x10ae19d991d0ad0eacf6dd9b85ae748d0c513,0x1042e7159be99306b4106bdf8309369f07604,
  0xf26a2fee76bdeef031d3de37a4c383ef71f3,0xea28d0c8f1554e37ac338bf75a536f0ec7ff,0xe12c01cf8577ed78814d1a5713b3c68e419f,0xe0c4652b80d7ad6b39fda89709cc16ae121a,0xddfca43b431a8d332516bdd6f746a4adf530,
  0xd08755605ba78c1d5ebf057696d6954d5c3c,0xd14eacb64ab7ac11e325099680f2abccf156,0xd1ef321dfec08c27834f83168c5645cd0f3d,0xc5250030187ccb2b38b14cd63c30d2eca437,0xc001c497a53deaacb3c55636030fc36c1285,
  0xb6cca871456f49ee3a2f4b35c11a628bacf8,0xae0420912288893a905418757ee4698b1e0e,0xa7d6c25bf88328aee7b1ef1545fcd12a9b8c,0xa6df28aa3813c893e21c6735362fbcaa6556,0x98e346c4da9347704b6bf9d4cfab6649bec2,
  0x818ba1cb73a3e58ae08de674217b99c87df3,0x7689f4dee3ad448cf8905973b63a78c779c1,0x767211b0d787c48380b3c353ae799067583b,0x913a6a1bf1d6e6a31e8272b4670cece87657,0xaf35839138fd092d68266fd560a8ef8a73bf,
  0xbdef4e8715784a627670f795d5554a8b7a38,0xc9305838f0582b57b46b69d6340a4aac41a6,0xc6f8fcedc1cd0b4ac1e06d16433eacaca16c,0xd15352a2eee1cc12319462d6809cfecce643,0xd94518ae9547acb260730316b952bacd5af4,
  0xe3e5967a1a194d95ba86b3b70dd4304dfd6d,0x1009e4ebf23238ff0a0e35077e722a16f7be5,0x110d4c60426233151bdda3298732752f0bce4,0x1243b63c72d7ff2ef01efdcd90d0cfd11ec98,0x1000406adc7e5b0026319e7b8066091f05abd,
  0x12b9493fd44847397e490544953e182929876,0x12a416970f11d138e107be2e95a803612c763,0x12e798a1fbb4773d5bcc1a3a96adb2712c3d2,0x13dae474dffea7517ebace049e02193b394d3,0x14ad3d5a75013162e80cb06ea48ec9f346e8b,
  0x14903ec5487c77620f8957f2a534fcc54bbeb,0x1338b0588db49f45f1bf90c09b17263d3a16d,0x1226b6aff875992ecd4225ee92226dd726e42,0x116a131eaeae0b1f048dac808c30bc9f1a7b1,0x10f3b80b8e777714d1d3ca5888166d0111223,
  0x110d7973fd49b516b6091c9c88a57c81114e1,0x1093cdc4086eaf0d3fa76206857db4190cb4e,0x1049b2624dd53f065f55563c82940e2305e57,0xf960e129638e8f80039b5d27d8bf41afd74a,0xe8468f8059344e14533743e75148e5cecf30,
  0xd927294bc3176cd76a1daa86dcbec24de865,0xd3cfb6451258cc5b1a4a5786a747796d5c2d,0xc409295cc9504b043d58c7e6264ae2ec6d8a,0xc555030d9fe42b21e93c98262e804b0c5e48,0xb8d4047079d34a1b5f69d685d0f7378bc05f,
  0xb6dae9445a7f89e994ea4785b9b72c8b7ea7,0xb53aa20bb88929c9bfc154a5addf122b614c,0xa86e6fcb3dcac8bcda4472854eb07faac836,0xaa20d3b63f3408d7dd9936c54fd80eca9a37,0xabe9468887f968fd854b7d855e4095cab79e,
  0xb4fc9ab0f34d49b7932a53059f3e45eb23d1,0xad8adb888dfb4932f7248c257daba86b21a4,0xa2d862f5cb4f283fc159ba651ba2888a4e5f,0x9c01b48fcc8d87b9da2aaa64eddad989f6f9,0xa161935d1c8d480e6118bde4fc63f189dd78,
  0xa4c5fbaf1e8ee867ae7ab10527957f2a4e98,0xab80c495554488f3eee3b9e5596334aaa431,0xb5ada037841109c540dc3e45a424704b2e14,0xb286c182ecfaa99175e77be59acaa5cb44df,0xb15c93805293c97540688f458d663e6b2023,
  0xb04471ac7f5bc95473f772257cba4ceaf5b4,0xad9b919b3853e91c0b9025c56856ab8ad14c,0xb1fbccc6a79fe9834c0a96a59245820b219e,0xb75398688085c9f144f7a5e5b8959e0b61f9,0xbc8a77a107e4aa5b65459125de9ffc2bab11,
  0xc3d1ae72aa492af0953d80c614706fac17a9,0xcd0506e5b5c44bb8670ff526609ab44caf0b,0xcc02e7fefd066bb18f71ebc666dac6ccdeb2,0xcb4fa768e717eb9e25e42ae65bb1f46cb463,0xbbc35ea43ab58a5980612e85e80f11ebefee,
  0xb771b9d7e9b069fc60d2c445c38a500b993d,0xb4c78a6b6d4aa9b92afafd85a403010b45d5,0xb2d55f567d73c99a07d4b8659e0ac18b47a4,0xaa8543f7466528de58463a65541250aab77f,0xb2cdc8444bc8e98b26bf78a5900858ab0ffd,
  0xb08005f8dca28962d338fc85870e364b1827,0xadbc481d15cba92f45c58c25767c46caf780,0xa621f1e70b21288ed5717e453c56646a8f01,0x9e446112363dc7e10dc384e4f8d8bfea067f,0x951dcda5c9b2e7249e904504b6bee8899482,
  0x84db63885cfea5ca2f89e2843502e08894ea,0x86d47ace56e885e53765a84433d7f4885cc1,0x996a52695e0c07575cab4a24afa3f6292149,0xb1f33ab93da9a9723c93284580c18baacc0d,0xbd11b712cf750a6650620a45e23df6cbae22,
  0xc1cbfda4f8538ad3b1e319e61187364c2870,0xcaad8d03ba77eb8d1b1e30a65217b36c8edb,0xd242ad15f2134c276e37a166898a166cfb01,0xec3741815e7a0e415a4e36674690948e3b90,0xfd5cdaebf9542fb569c9e3c7d74da70f7b86,
  0x10038249f9733f00ac9cdd5c808d993301f47]

private def unpackMoment (word trend offset bits : ℕ) : ℕ :=
  (trend*732051/1000000 + ((word >>> offset) &&& ((1 <<< bits)-1))) - (1 <<< (bits-1))

private def makeBin (k : ℕ) (word : ℕ) : BinRow :=
  let b := if k<245 then 1000000-2048*k else 500000-2048*(k-245)
  let a := max (if k<245 then 500000 else 366026) (b-2048)
  let w := b-a
  let s1 := w*(w+1)/2
  let s2 := w*(w+1)*(2*w+1)/6
  let s3 := s1*s1
  let s4 := w*(w+1)*(2*w+1)*(3*w*w+3*w-1)/30
  let u := 2*b+1
  let m0 := u*w-2*s1
  let m1 := u*s1-2*s2
  let m2 := u*s2-2*s3
  let m3 := u*s3-2*s4
  ⟨a,b,⟨unpackMoment word m0 0 21,unpackMoment word m1 21 31,
    unpackMoment word m2 52 41,unpackMoment word m3 93 52,m0,m1,m2,m3⟩⟩

def binRow (k : ℕ) : BinRow :=
  match momentWords[k]? with
  | some word => makeBin k word
  | none => ⟨0,0,FiniteMoment.Totals.zero⟩

def binRows : Array BinRow := (Array.range 311).map binRow

theorem binRows_size : binRows.size = 311 := by simp [binRows]

end OMA.A079411.CenterCert
end

-- FiniteSignal
section
namespace OMA.A079411.CenterCert

def projectionQ : Fin 3 → Pair :=
  ![(835447/10^8, 493535/10^8), (1243370/10^8, 1505650/10^8), (372375/10^8, 908103/10^8)]

def dotQ (p z : Pair) : ℚ := p.1*z.1+p.2*z.2

noncomputable def linearProjection (p : Pair) (z : ℂ) : ℝ := (p.1:ℝ)*z.re+(p.2:ℝ)*z.im

theorem dotQ_correct (p z : Pair) : (dotQ p z:ℝ) = linearProjection p (val z) := by
  simp [dotQ,linearProjection,val]

theorem projection_lower (p z : Pair) (Z : ℂ) (e : ℚ) (he : ‖Z-val z‖ ≤ (e:ℝ)) :
    ((dotQ p z-l1 p*e:ℚ):ℝ) ≤ linearProjection p Z := by
  have hr := (Complex.abs_re_le_norm (Z-val z)).trans he
  have hi := (Complex.abs_im_le_norm (Z-val z)).trans he
  have h1 := mul_le_mul_of_nonneg_left hr (abs_nonneg (p.1:ℝ))
  have h2 := mul_le_mul_of_nonneg_left hi (abs_nonneg (p.2:ℝ))
  rw [←abs_mul] at h1 h2
  have h := add_le_add (neg_le_of_abs_le h1) (neg_le_of_abs_le h2)
  rw [Complex.sub_re,Complex.sub_im] at h
  push_cast
  rw [dotQ_correct]
  simp only [l1,Rat.cast_add,Rat.cast_abs,linearProjection]
  linarith

def rowLowerQ (k : ℕ) : ℚ :=
  let b := binRow k
  ∑ i : Fin 3,
    (dotQ (projectionQ i) (blockQ i b.left b.right b.totals.atIndex)
      - l1 (projectionQ i) * errorQ i b.left b.right b.totals.atIndex)

noncomputable def rowProjection (k : ℕ) : ℝ :=
  let b := binRow k
  ∑ i : Fin 3, linearProjection (projectionQ i) (realBlock i b.left b.right b.totals.atIndex)

theorem row_lower (k : ℕ) (hb : 366026 ≤ (binRow k).right) (hb' : (binRow k).right ≤ 1000000) :
    (rowLowerQ k:ℝ) ≤ rowProjection k := by
  unfold rowProjection rowLowerQ
  push_cast only [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  exact projection_lower _ _ _ _ (blockQ_error _ _ _ _ hb hb')

def groupLowerQ (j : ℕ) : ℚ := ∑ k ∈ Finset.range (min 8 (311-8*j)), rowLowerQ (8*j+k)

end OMA.A079411.CenterCert
end

-- FiniteGroupCheck
section
namespace OMA.A079411.CenterCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def groupBoundData : Array ℤ := #[27930304,52902346,2804824,2096384,41149399,62927434,37842870,9015896,-4254736,-2417571,-645149,-1310295,6401056,33602342,36267968,1404002,29727843,74424215,2317956,70176835,110829127,31408624,-7057224,-939580,660109,-466952,1495344,1824716,101638891,86799677,17650919,42248771,6311208,24397667,4206463,-1662068,1146246,86448856,10654536]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def groupBound (j : ℕ) : ℚ := (groupBoundData[j]?.getD 0 : ℤ)/10^9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_0 : groupBound 0 ≤ groupLowerQ 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_1 : groupBound 1 ≤ groupLowerQ 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_2 : groupBound 2 ≤ groupLowerQ 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_3 : groupBound 3 ≤ groupLowerQ 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_4 : groupBound 4 ≤ groupLowerQ 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_5 : groupBound 5 ≤ groupLowerQ 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_6 : groupBound 6 ≤ groupLowerQ 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_7 : groupBound 7 ≤ groupLowerQ 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_8 : groupBound 8 ≤ groupLowerQ 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_9 : groupBound 9 ≤ groupLowerQ 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_10 : groupBound 10 ≤ groupLowerQ 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_11 : groupBound 11 ≤ groupLowerQ 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_12 : groupBound 12 ≤ groupLowerQ 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_13 : groupBound 13 ≤ groupLowerQ 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_14 : groupBound 14 ≤ groupLowerQ 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_15 : groupBound 15 ≤ groupLowerQ 15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_16 : groupBound 16 ≤ groupLowerQ 16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_17 : groupBound 17 ≤ groupLowerQ 17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_18 : groupBound 18 ≤ groupLowerQ 18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_19 : groupBound 19 ≤ groupLowerQ 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_20 : groupBound 20 ≤ groupLowerQ 20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_21 : groupBound 21 ≤ groupLowerQ 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_22 : groupBound 22 ≤ groupLowerQ 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_23 : groupBound 23 ≤ groupLowerQ 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_24 : groupBound 24 ≤ groupLowerQ 24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_25 : groupBound 25 ≤ groupLowerQ 25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_26 : groupBound 26 ≤ groupLowerQ 26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_27 : groupBound 27 ≤ groupLowerQ 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_28 : groupBound 28 ≤ groupLowerQ 28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_29 : groupBound 29 ≤ groupLowerQ 29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_30 : groupBound 30 ≤ groupLowerQ 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_31 : groupBound 31 ≤ groupLowerQ 31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_32 : groupBound 32 ≤ groupLowerQ 32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_33 : groupBound 33 ≤ groupLowerQ 33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_34 : groupBound 34 ≤ groupLowerQ 34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_35 : groupBound 35 ≤ groupLowerQ 35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_36 : groupBound 36 ≤ groupLowerQ 36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_37 : groupBound 37 ≤ groupLowerQ 37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signal_group_38 : groupBound 38 ≤ groupLowerQ 38 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_group_bounds (j : Fin 39) : groupBound j.val ≤ groupLowerQ j.val := by
  fin_cases j
  · exact signal_group_0
  · exact signal_group_1
  · exact signal_group_2
  · exact signal_group_3
  · exact signal_group_4
  · exact signal_group_5
  · exact signal_group_6
  · exact signal_group_7
  · exact signal_group_8
  · exact signal_group_9
  · exact signal_group_10
  · exact signal_group_11
  · exact signal_group_12
  · exact signal_group_13
  · exact signal_group_14
  · exact signal_group_15
  · exact signal_group_16
  · exact signal_group_17
  · exact signal_group_18
  · exact signal_group_19
  · exact signal_group_20
  · exact signal_group_21
  · exact signal_group_22
  · exact signal_group_23
  · exact signal_group_24
  · exact signal_group_25
  · exact signal_group_26
  · exact signal_group_27
  · exact signal_group_28
  · exact signal_group_29
  · exact signal_group_30
  · exact signal_group_31
  · exact signal_group_32
  · exact signal_group_33
  · exact signal_group_34
  · exact signal_group_35
  · exact signal_group_36
  · exact signal_group_37
  · exact signal_group_38

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem total_group_bound : 99995/100000 ≤ ∑ j ∈ Finset.range 39, groupBound j := by decide +kernel

end OMA.A079411.CenterCert
end

-- FiniteGroupSum
section
namespace OMA.A079411.CenterCert

theorem group_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, groupLowerQ j = ∑ k ∈ Finset.range (min (8*n) 311), rowLowerQ k := by
  induction n with
  | zero => simp
  | succ j ih =>
    have idx : min (8*(j+1)) 311 = min (8*j) 311 + min 8 (311-8*j) := by omega
    rw [Finset.sum_range_succ,ih,idx,Finset.sum_range_add]
    apply congrArg (fun t : ℚ => (∑ k ∈ Finset.range (min (8*j) 311), rowLowerQ k) + t)
    by_cases h : 8*j ≤ 311
    · simp [groupLowerQ,min_eq_left h]
    · have hh : 311-8*j=0 := by omega
      simp [groupLowerQ, hh]

theorem binRow_right_bounds (k : ℕ) (hk : k < 311) :
    366026 ≤ (binRow k).right ∧ (binRow k).right ≤ 1000000 := by
  have h : ∀ j : Fin 311, 366026 ≤ (binRow j.val).right ∧ (binRow j.val).right ≤ 1000000 := by decide +kernel
  exact h ⟨k,hk⟩

theorem projected_sum_lower {lo : ℚ} (h : lo ≤ ∑ j ∈ Finset.range 39, groupLowerQ j) :
    (lo:ℝ) ≤ ∑ k ∈ Finset.range 311, rowProjection k := by
  rw [group_sum] at h
  norm_num at h
  have hc : (lo:ℝ) ≤ (((∑ k ∈ Finset.range 311, rowLowerQ k):ℚ):ℝ) := Rat.cast_le.mpr h
  push_cast at hc
  refine hc.trans (Finset.sum_le_sum ?_)
  intro k hk
  obtain ⟨hl,hu⟩ := binRow_right_bounds k (Finset.mem_range.mp hk)
  exact row_lower k hl hu

end OMA.A079411.CenterCert
end

-- FiniteLower
section
namespace OMA.A079411.CenterCert

theorem projected_signal_lower :
    99995/100000 ≤ ∑ k ∈ Finset.range 311, rowProjection k := by
  have h : 99995/100000 ≤ ∑ j ∈ Finset.range 39, groupLowerQ j := by
    refine total_group_bound.trans (Finset.sum_le_sum ?_)
    intro j hj
    exact all_group_bounds ⟨j,Finset.mem_range.mp hj⟩
  have hh := projected_sum_lower h
  push_cast at hh
  exact hh

theorem projection_cfun (i : Fin 3) (z : ℂ) :
    linearProjection (projectionQ i) z = (_root_.A079411.KernelNodes.cfun i*z).re := by
  fin_cases i <;> norm_num [linearProjection,projectionQ,_root_.A079411.KernelNodes.cfun,
    _root_.A079411.KernelNodes.entry,_root_.A079411.KernelNodes.coeff,Complex.mul_re] <;> ring

theorem signal_lower_complex :
    99995/100000 ≤ (∑ i : Fin 3, _root_.A079411.KernelNodes.cfun i *
       ∑ k ∈ Finset.range 311, realBlock i (binRow k).left (binRow k).right (binRow k).totals.atIndex).re := by
  have h := projected_signal_lower
  simp only [rowProjection,projection_cfun] at h
  rw [Finset.sum_comm] at h
  simpa only [Finset.mul_sum,Complex.re_sum] using h

end OMA.A079411.CenterCert
end

-- FiniteOptimized
section
namespace OMA.A079411

def inc (f : ℕ → ℕ) (x h : ℕ) : ℕ := f (x + h) - f x

def envelopeRow (f : ℕ → ℕ) (h : ℕ) (b : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  if h = 0 then (0, 0)
  else if h = 1 then (0, 1)
  else
    let nestedLo := (b (b (h / 2)).1).1
    let nestedHi := (b (b ((h + 1) / 2)).2).2
    (min (min (min (h - nestedHi) (f h)) (f (h + 1) - 1)) ((b (h - 1)).1 + 1),
     max (max (max (h - nestedLo) (f h)) (f (h + 1) - 1)) (b (h - 1)).2)

def envelopeTable (f : ℕ → ℕ) : ℕ → Array (ℕ × ℕ)
  | 0 => #[(0, 0)]
  | n + 1 =>
    let prev := envelopeTable f n
    prev.push (envelopeRow f (n + 1) (fun i => prev[i]?.getD (0, 0)))

@[simp] theorem envelopeTable_size (f : ℕ → ℕ) (n : ℕ) :
    (envelopeTable f n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [envelopeTable, ih]

def tableValue (f : ℕ → ℕ) (n i : ℕ) : ℕ × ℕ :=
  (envelopeTable f n)[i]?.getD (0, 0)

def envelope (f : ℕ → ℕ) (i : ℕ) : ℕ × ℕ := tableValue f i i

theorem tableValue_of_le (f : ℕ → ℕ) {i n : ℕ} (hi : i ≤ n) :
    tableValue f n i = envelope f i := by
  induction n with
  | zero => have : i = 0 := by omega
            subst i; rfl
  | succ n ih =>
    by_cases hin : i ≤ n
    · have hne : i ≠ n+1 := by omega
      simpa [tableValue, envelopeTable, Array.getElem?_push, hne] using ih hin
    · have : i = n+1 := by omega
      subst i; rfl

theorem envelope_succ (f : ℕ → ℕ) (n : ℕ) :
    envelope f (n+1) = envelopeRow f (n+1) (tableValue f n) := by
  simp only [envelope, tableValue, envelopeTable, Array.getElem?_push, envelopeTable_size,
    if_true, Option.getD_some]
  rfl

private theorem envelopeRow_le {f : ℕ → ℕ} {b : ℕ → ℕ × ℕ} {h : ℕ}
    (hf : f h ≤ h) (hstep : f (h+1)-1 ≤ h) (hprev : (b (h-1)).2 ≤ h) :
    (envelopeRow f h b).1 ≤ h ∧ (envelopeRow f h b).2 ≤ h := by
  by_cases hz : h = 0
  · simp [envelopeRow, hz]
  by_cases ho : h = 1
  · simp [envelopeRow, ho]
  simp only [envelopeRow, if_neg hz, if_neg ho, min_le_iff, max_le_iff]
  omega

theorem envelope_le {f : ℕ → ℕ} (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hlip : ∀ x h, inc f x h ≤ h) (i : ℕ) :
    (envelope f i).1 ≤ i ∧ (envelope f i).2 ≤ i := by
  induction i with
  | zero => exact ⟨le_refl 0, le_refl 0⟩
  | succ i ih =>
    rw [envelope_succ]
    apply envelopeRow_le
    · simpa [inc, hf0] using hlip 0 (i+1)
    · simpa [inc, hf1, Nat.add_comm] using hlip 1 (i+1)
    · simpa [envelope] using le_trans ih.2 (Nat.le_succ i)

theorem envelope_eq_row {f : ℕ → ℕ} (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hlip : ∀ x h, inc f x h ≤ h) (h : ℕ) :
    envelope f h = envelopeRow f h (envelope f) := by
  cases h with
  | zero => rfl
  | succ n =>
    rw [envelope_succ]
    by_cases hn : n = 0
    · subst n; rfl
    have hz : n+1 ≠ 0 := by omega
    have ho : n+1 ≠ 1 := by omega
    have hk : (n+1)/2 ≤ n := by omega
    have hj : (n+1+1)/2 ≤ n := by omega
    have hk' := le_trans (envelope_le hf0 hf1 hlip ((n+1)/2)).1 hk
    have hj' := le_trans (envelope_le hf0 hf1 hlip ((n+1+1)/2)).2 hj
    simp only [envelopeRow, if_neg hz, if_neg ho, tableValue_of_le f hk,
      tableValue_of_le f hj, tableValue_of_le f hk', tableValue_of_le f hj',
      Nat.add_sub_cancel, tableValue_of_le f (le_refl n)]

structure EnvelopeConditions (f : ℕ → ℕ) (H : ℕ) (b : ℕ → ℕ × ℕ) : Prop where
  row (h : ℕ) (hh : h ≤ H) : b h = envelopeRow f h b
  lowerMono {i j : ℕ} : i ≤ j → j ≤ H → (b i).1 ≤ (b j).1
  upperMono {i j : ℕ} : i ≤ j → j ≤ H → (b i).2 ≤ (b j).2

theorem EnvelopeConditions.upperLe {f b H} (hb : EnvelopeConditions f H b)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hlip : ∀ x h, inc f x h ≤ h)
    (i : ℕ) (hi : i ≤ H) : (b i).2 ≤ i := by
  induction i with
  | zero => simp [hb.row 0 hi, envelopeRow]
  | succ i ih =>
    rw [hb.row (i+1) hi]
    apply (envelopeRow_le _ _ _).2
    · simpa [inc, hf0] using hlip 0 (i+1)
    · simpa [inc, hf1, Nat.add_comm] using hlip 1 (i+1)
    · simpa using le_trans (ih (by omega)) (Nat.le_succ i)

theorem envelope_bounds {f : ℕ → ℕ} {H : ℕ} {b : ℕ → ℕ × ℕ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hmono : Monotone f)
    (hlip : ∀ x h, inc f x h ≤ h)
    (hrec : ∀ n, 2 ≤ n → f n = n - f (f ((n + 1) / 2)))
    (hb : EnvelopeConditions f H b) :
    ∀ h ≤ H, ∀ x, (b h).1 ≤ inc f x h ∧ inc f x h ≤ (b h).2 := by
  have fle (x : ℕ) : f x ≤ x := by simpa [inc, hf0] using hlip 0 x
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hH x
    rw [hb.row h hH]
    by_cases hz : h = 0
    · simp [hz, envelopeRow, inc]
    by_cases ho : h = 1
    · subst h
      simpa [envelopeRow] using hlip x 1
    have hh : 2 ≤ h := by omega
    simp only [envelopeRow, if_neg hz, if_neg ho, min_le_iff, le_max_iff]
    by_cases hx0 : x = 0
    · subst x
      simp [inc, hf0]
    by_cases hx1 : x = 1
    · subst x
      simp [inc, hf1, Nat.add_comm]
    have hx : 2 ≤ x := by omega
    let j := (x + 1) / 2
    let k := (x + h + 1) / 2
    let u := k - j
    let v := inc f j u
    have hhalf : h / 2 ≤ u ∧ u ≤ (h + 1) / 2 := by dsimp [u, k, j]; omega
    have hjk : j ≤ k := by dsimp [j, k]; omega
    have hju : j + u = k := by dsimp [u]; omega
    have hfv : f j + v = f k := by
      have := hmono hjk
      dsimp [v, inc]; rw [hju]; omega
    have hu : u < h := by omega
    have hvu : v ≤ u := hlip j u
    have hv : v < h := by omega
    have huv := ih u hu (by omega) j
    have hvw := ih v hv (by omega) (f j)
    have hLo : (b (h / 2)).1 ≤ v :=
      le_trans (hb.lowerMono hhalf.1 (by omega)) huv.1
    have hHi : v ≤ (b ((h + 1) / 2)).2 :=
      le_trans huv.2 (hb.upperMono hhalf.2 (by omega))
    have hlo : (b (b (h / 2)).1).1 ≤ inc f (f j) v :=
      le_trans (hb.lowerMono hLo (by omega)) hvw.1
    have hhi : inc f (f j) v ≤ (b (b ((h + 1) / 2)).2).2 :=
      le_trans hvw.2 (hb.upperMono hHi (le_trans (hb.upperLe hf0 hf1 hlip _ (by omega)) (by omega)))
    have id : inc f x h + inc f (f j) v = h := by
      have hfx := hrec x hx
      have hfxh := hrec (x + h) (by omega)
      change f x = x - f (f j) at hfx
      change f (x + h) = x + h - f (f k) at hfxh
      have hboundj : f (f j) ≤ x := by
        have := fle (f j); have := fle j; dsimp [j] at *; omega
      have hboundk : f (f k) ≤ x + h := by
        have := fle (f k); have := fle k; dsimp [k] at *; omega
      have hff := hmono (hmono hjk)
      have hinc := hmono (show x ≤ x+h by omega)
      unfold inc
      rw [hfv]
      omega
    constructor
    · exact Or.inl (Or.inl (Or.inl (by omega)))
    · exact Or.inl (Or.inl (Or.inl (by omega)))

theorem computed_envelope_bounds {f : ℕ → ℕ} {H : ℕ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hmono : Monotone f)
    (hlip : ∀ x h, inc f x h ≤ h)
    (hrec : ∀ n, 2 ≤ n → f n = n - f (f ((n + 1) / 2)))
    (hlo : ∀ {i j : ℕ}, i ≤ j → j ≤ H → (tableValue f H i).1 ≤ (tableValue f H j).1)
    (hhi : ∀ {i j : ℕ}, i ≤ j → j ≤ H → (tableValue f H i).2 ≤ (tableValue f H j).2) :
    ∀ h ≤ H, ∀ x, (tableValue f H h).1 ≤ inc f x h ∧ inc f x h ≤ (tableValue f H h).2 := by
  have hb : EnvelopeConditions f H (envelope f) := by
    constructor
    · exact fun i _ => envelope_eq_row hf0 hf1 hlip i
    · intro i j hij hj
      simpa [tableValue_of_le f hj, tableValue_of_le f (le_trans hij hj)] using hlo hij hj
    · intro i j hij hj
      simpa [tableValue_of_le f hj, tableValue_of_le f (le_trans hij hj)] using hhi hij hj
  intro h hh x
  rw [tableValue_of_le f hh]
  exact envelope_bounds hf0 hf1 hmono hlip hrec hb h hh x

private theorem mono_below {g : ℕ → ℕ} {h : ℕ}
    (hs : ∀ i < h, g i ≤ g (i + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ h) : g i ≤ g j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih => exact le_trans (ih (by omega)) (hs j (by omega))

private theorem step_below {g : ℕ → ℕ} {h : ℕ}
    (hs : ∀ i < h, g (i + 1) ≤ g i + 1) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ h)
    (hstep : j ≤ i+1) : g j ≤ g i+1 := by
  rcases show i = j ∨ j = i+1 by omega with rfl | rfl
  · omega
  · exact hs i (by omega)

theorem envelope_steps {f : ℕ → ℕ} (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfMono : Monotone f) (hlip : ∀ x t, inc f x t ≤ t) (h : ℕ) :
    (envelope f h).1 ≤ (envelope f (h+1)).1 ∧
    (envelope f h).2 ≤ (envelope f (h+1)).2 ∧
    (envelope f (h+1)).2 ≤ (envelope f h).2+1 := by
  let l := fun j => (envelope f j).1
  let u := fun j => (envelope f j).2
  change l h ≤ l (h+1) ∧ u h ≤ u (h+1) ∧ u (h+1) ≤ u h+1
  have repr (i : ℕ) (hi : 2 ≤ i) :
      l i = min (min (min (i-u (u ((i+1)/2))) (f i)) (f (i+1)-1)) (l (i-1)+1) ∧
      u i = max (max (max (i-l (l (i/2))) (f i)) (f (i+1)-1)) (u (i-1)) := by
    have he := envelope_eq_row hf0 hf1 hlip i
    simpa only [envelopeRow, if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega), l, u]
      using And.intro (congrArg Prod.fst he) (congrArg Prod.snd he)
  have flu (i : ℕ) : f (i+1) ≤ f i + 1 := by
    have hv := hlip i 1
    unfold inc at hv
    omega
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hz : h = 0
    · subst h; exact ⟨Nat.le_refl 0, Nat.zero_le 1, Nat.le_refl 1⟩
    by_cases ho : h = 1
    · subst h
      have hu2 : u 2 ≤ 2 := (envelope_le hf0 hf1 hlip 2).2
      have r := (repr 2 (by decide)).2
      have h12 : u 1 ≤ u 2 := by rw [r]; exact le_max_right _ _
      exact ⟨Nat.zero_le _, h12, hu2⟩
    have hh : 2 ≤ h := by omega
    have bounds := repr h hh
    have next := repr (h+1) (by omega)
    have monoL {i j : ℕ} (hij : i ≤ j) (hj : j ≤ h) : l i ≤ l j :=
      mono_below (fun m hm => (ih m hm).1) hij hj
    have monoU {i j : ℕ} (hij : i ≤ j) (hj : j ≤ h) : u i ≤ u j :=
      mono_below (fun m hm => (ih m hm).2.1) hij hj
    have nearU {i j : ℕ} (hij : i ≤ j) (hj : j ≤ h) (hstep : j ≤ i+1) : u j ≤ u i+1 :=
      step_below (fun m hm => (ih m hm).2.2) hij hj hstep
    have hlenL : l ((h+1)/2) ≤ h :=
      le_trans (envelope_le hf0 hf1 hlip ((h+1)/2)).1 (by omega)
    have hlenU : u ((h+1+1)/2) ≤ h :=
      le_trans (envelope_le hf0 hf1 hlip ((h+1+1)/2)).2 (by omega)
    have horderL : l (l (h/2)) ≤ l (l ((h+1)/2)) :=
      monoL (monoL (by omega) (by omega)) hlenL
    have horderU : u (u ((h+1+1)/2)) ≤ u (u ((h+1)/2))+1 :=
      nearU (monoU (by omega) (by omega)) hlenU (nearU (by omega) (by omega) (by omega))
    have oldL : l h ≤ h-u (u ((h+1)/2)) ∧ l h ≤ f h ∧ l h ≤ f (h+1)-1 := by
      rw [bounds.1]; simp
    have oldU : h-l (l (h/2)) ≤ u h ∧ f h ≤ u h ∧ f (h+1)-1 ≤ u h := by
      rw [bounds.2]; simp
    have hfF := hfMono (show h ≤ h+1 by omega)
    have hfG := hfMono (show h+1 ≤ h+1+1 by omega)
    have hfS := flu h
    have hfT := flu (h+1)
    constructor
    · rw [next.1]
      simp only [le_min_iff, Nat.add_sub_cancel]
      omega
    constructor
    · rw [next.2]; simpa only [Nat.add_sub_cancel] using
        (le_max_right (max (max (h+1-l (l ((h+1)/2))) (f (h+1))) (f (h+1+1)-1))
          (u (h+1-1)))
    · rw [next.2]
      simp only [max_le_iff, Nat.add_sub_cancel]
      omega

theorem envelopeTable_bounds {f : ℕ → ℕ} (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfMono : Monotone f) (hlip : ∀ x t, inc f x t ≤ t)
    (hrec : ∀ n, 2 ≤ n → f n = n - f (f ((n + 1) / 2)))
    (H h : ℕ) (hh : h ≤ H) (x : ℕ) :
    (tableValue f H h).1 ≤ inc f x h ∧ inc f x h ≤ (tableValue f H h).2 := by
  apply computed_envelope_bounds hf0 hf1 hfMono hlip hrec _ _ h hh x
  · intro i j hij hj
    rw [tableValue_of_le f (le_trans hij hj), tableValue_of_le f hj]
    exact mono_below (h := j) (fun m _ => (envelope_steps hf0 hf1 hfMono hlip m).1) hij le_rfl
  · intro i j hij hj
    rw [tableValue_of_le f (le_trans hij hj), tableValue_of_le f hj]
    exact mono_below (h := j) (fun m _ => (envelope_steps hf0 hf1 hfMono hlip m).2.1) hij le_rfl

theorem finite_increment_error {f : ℕ → ℕ} (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfMono : Monotone f) (hlip : ∀ x t, inc f x t ≤ t)
    (hrec : ∀ n, 2 ≤ n → f n = n - f (f ((n + 1) / 2)))
    (H : ℕ) (a : ℝ) (B : ℕ → ℝ)
    (lo : ∀ h ≤ H, a*h - B h ≤ ((tableValue f H h).1 : ℝ))
    (hi : ∀ h ≤ H, ((tableValue f H h).2 : ℝ) ≤ a*h + B h)
    (h : ℕ) (hh : h ≤ H) (x : ℕ) :
    |((f (x+h) : ℝ) - a*(x+h)) - ((f x : ℝ) - a*x)| ≤ B h := by
  obtain ⟨hl, hu⟩ := envelopeTable_bounds hf0 hf1 hfMono hlip hrec H h hh x
  have hmono := hfMono (show x ≤ x+h by omega)
  have hl' : ((tableValue f H h).1 : ℝ) ≤ (inc f x h : ℝ) := by exact_mod_cast hl
  have hu' : (inc f x h : ℝ) ≤ ((tableValue f H h).2 : ℝ) := by exact_mod_cast hu
  have l' := le_trans (lo h hh) hl'
  have u' := le_trans hu' (hi h hh)
  simp only [inc, Nat.cast_sub hmono] at l' u'
  rw [abs_le]
  constructor <;> linarith

end OMA.A079411

namespace OMA.A079411

theorem short_envelope_rec {f : ℕ → ℕ} (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hm : Monotone f) (hl : ∀ x t, inc f x t ≤ t) (n : ℕ) (hn : 2 ≤ n) :
    (envelope f n).1 = min (n - (envelope f (envelope f ((n+1)/2)).2).2) (f (n+1)-1) ∧
    (envelope f n).2 = max (n - (envelope f (envelope f (n/2)).1).1) (f n) := by
  let l := fun i => (envelope f i).1
  let u := fun i => (envelope f i).2
  let lo := fun i => min (i-u (u ((i+1)/2))) (f (i+1)-1)
  let hi := fun i => max (i-l (l (i/2))) (f i)
  change l n = lo n ∧ u n = hi n
  have ml : Monotone l := monotone_nat_of_le_succ (fun i => (envelope_steps h0 h1 hm hl i).1)
  have mu : Monotone u := monotone_nat_of_le_succ (fun i => (envelope_steps h0 h1 hm hl i).2.1)
  have fnext (i : ℕ) : f (i+1) ≤ f i+1 := by
    have hv := hl i 1
    unfold inc at hv
    omega
  have clamped (i : ℕ) (hi2 : 2 ≤ i) :
      l i = min (lo i) (l (i-1)+1) ∧ u i = max (hi i) (u (i-1)) := by
    have hr := envelope_eq_row h0 h1 hl i
    have hrow := And.intro (congrArg Prod.fst hr) (congrArg Prod.snd hr)
    simp only [envelopeRow, if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega)] at hrow
    change l i = min (min (min _ (f i)) _) _ ∧ u i = max (max (max _ (f i)) _) _ at hrow
    have hf : f (i+1) - 1 ≤ f i := by have := fnext i; omega
    unfold lo hi
    constructor
    · rw [hrow.1, min_assoc (i-u (u ((i+1)/2))) (f i) (f (i+1)-1), min_eq_right hf]
    · rw [hrow.2, max_assoc (i-l (l (i/2))) (f i) (f (i+1)-1), max_eq_left hf]
  have liftL {i j : ℕ} (hij : i ≤ j) (hj : j ≤ i+1) : l j ≤ l i+1 := by
    by_cases he : j = i
    · subst j; omega
    have e : j = i+1 := by omega
    subst j
    by_cases hz : i = 0
    · subst i; exact Nat.zero_le 1
    have hc := (clamped (i+1) (by omega)).1
    rw [hc]
    simpa only [Nat.add_sub_cancel] using min_le_right (lo (i+1)) (l (i+1-1)+1)
  have core_lo (i : ℕ) : lo (i+1) ≤ lo i+1 := by
    have hu : u (u ((i+1)/2)) ≤ u (u ((i+1+1)/2)) := mu (mu (by omega))
    have hf := fnext (i+1)
    unfold lo
    omega
  have core_hi (i : ℕ) : hi i ≤ hi (i+1) := by
    have hs := liftL (i := i/2) (j := (i+1)/2) (by omega) (by omega)
    have hd := liftL (ml (show i/2 ≤ (i+1)/2 by omega)) hs
    have hf := hm (show i ≤ i+1 by omega)
    unfold hi
    omega
  induction n, hn using Nat.le_induction with
  | base =>
    have hc := clamped 2 (le_refl 2)
    have ul : u 1 = 1 := rfl
    have ll : l 1 = 0 := rfl
    have low : lo 2 ≤ 1 := by
      dsimp only [lo]; change min (2-u (u 1)) _ ≤ 1
      rw [ul, ul]; exact min_le_left _ _
    have high : 1 ≤ hi 2 := le_trans (by simpa [h1] using hm (show 1 ≤ 2 by decide)) (le_max_right _ _)
    simpa only [show 2-1=1 by decide, ul, ll, zero_add, min_eq_left low, max_eq_left high] using hc
  | succ n hn ih =>
    have hc := clamped (n+1) (by omega)
    simpa only [Nat.add_sub_cancel, ih.1, ih.2, min_eq_left (core_lo n),
      max_eq_left (core_hi n)] using hc

end OMA.A079411

namespace OMA.A079411.Compact

def prefixRank : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => x%2 + prefixRank k (x/2)

theorem prefixRank_add (k l x : ℕ) :
    prefixRank (k+l) x = prefixRank k x + prefixRank l (x/2^k) := by
  induction k generalizing x with
  | zero => simp [prefixRank]
  | succ k ih =>
    rw [Nat.succ_add, prefixRank, prefixRank, ih, Nat.div_div_eq_div_mul, pow_succ', Nat.add_assoc]

theorem prefixRank_mod (k x : ℕ) : prefixRank k (x%2^k) = prefixRank k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', prefixRank, prefixRank, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

theorem prefixRank_zero (k : ℕ) : prefixRank k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixRank, ih]

theorem prefixRank_succ (k x : ℕ) : prefixRank (k+1) x = prefixRank k x + (x/2^k)%2 := by
  rw [prefixRank_add, prefixRank, prefixRank, Nat.add_zero]

def rankByteDigits : ℕ := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
def rankByte (x : ℕ) := (rankByteDigits >>> (4*(x%256))) &&& 15

private theorem byte_table (b : Fin 256) : rankByte b.val = prefixRank 8 b.val := by
  have h : ∀ a : Fin 256, rankByte a.val = prefixRank 8 a.val := by decide +kernel
  exact h b

theorem rankByte_eq (x : ℕ) : rankByte x = prefixRank 8 x := by
  have h := byte_table ⟨x%256, Nat.mod_lt _ (by decide)⟩
  have e : rankByte x = rankByte (x%256) := by simp [rankByte]
  exact e.trans (h.trans (prefixRank_mod 8 x))

def rankBytes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => if x=0 then 0 else rankByte x + rankBytes k (x/256)

theorem rankBytes_eq (k x : ℕ) : rankBytes k x = prefixRank (8*k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    by_cases hz : x=0
    · subst x; simp [rankBytes, prefixRank_zero]
    · rw [rankBytes, if_neg hz, rankByte_eq, ih, show 8*(k+1)=8+8*k by omega, prefixRank_add]
      rfl

def count64 (x : ℕ) : ℕ := rankBytes 8 x

theorem count64_prefix (x t : ℕ) (ht : t ≤ 64) :
    count64 (x%2^t) = prefixRank t x := by
  rw [count64, rankBytes_eq]
  change prefixRank 64 (x%2^t) = _
  have h := prefixRank_add t (64-t) (x%2^t)
  rw [show t+(64-t)=64 by omega, Nat.mod_div_self, prefixRank_zero, Nat.add_zero, prefixRank_mod] at h
  exact h

theorem count64_of_mask (x t : ℕ) (ht : t ≤ 64) :
    count64 (x &&& ((1 <<< t)-1)) = prefixRank t x := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, count64_prefix _ _ ht]

def compactField (code i : ℕ) : ℕ :=
  let base := code &&& 1048575
  let even := (code >>> 20) &&& 1
  let exception := (code >>> 21) &&& 1
  let varied := (i+1-even)/2
  let group := varied/64
  let offset := varied%64
  let countBefore := (code >>> (22+10*group)) &&& 1023
  let bits := (code >>> (112+64*group)) &&& ((1 <<< offset)-1)
  base + i-varied + countBefore + count64 bits - (if 2 ≤ i then exception else 0)

def rankHdr (c g : ℕ) := (c >>> (22+10*g)) &&& 1023
def rawBits (c : ℕ) := c >>> 112
def highBits (c g : ℕ) := rawBits c >>> (64*g)
def mode (c : ℕ) := (c >>> 20) &&& 1
def except (c : ℕ) := (c >>> 21) &&& 1
def baseValue (c : ℕ) := c &&& 1048575

def goodRanks (c : ℕ) : Bool :=
  decide (rankHdr c 0 = 0 ∧ ∀ g : Fin 8, rankHdr c (g.val+1) = rankHdr c g.val + prefixRank 64 (highBits c g.val))

theorem rankHdr_correct {c : ℕ} (h : goodRanks c = true) {g : ℕ} (hg : g ≤ 8) :
    rankHdr c g = prefixRank (64*g) (rawBits c) := by
  have H := of_decide_eq_true h
  induction g with
  | zero => simpa [prefixRank] using H.1
  | succ g ih =>
    have step := H.2 ⟨g, by omega⟩
    change rankHdr c (g+1) = rankHdr c g + prefixRank 64 (highBits c g) at step
    rw [show 64*(g+1)=64*g+64 by omega, prefixRank_add, step, ih (by omega)]
    simp only [highBits,Nat.shiftRight_eq_div_pow]

theorem group_rank {c : ℕ} (h : goodRanks c = true) {v : ℕ} (hv : v ≤ 512) :
    rankHdr c (v/64) + prefixRank (v%64) (highBits c (v/64)) = prefixRank v (rawBits c) := by
  rw [rankHdr_correct h (by omega)]
  have H := prefixRank_add (64*(v/64)) (v%64) (rawBits c)
  rw [show 64*(v/64)+v%64=v by omega] at H
  simpa only [highBits,Nat.shiftRight_eq_div_pow] using H.symm

theorem field_rank {c r : ℕ} (h : goodRanks c = true) (m : mode c = 0) (hr : r ≤ 1024) :
    compactField c r = baseValue c + r - (r+1)/2 + prefixRank ((r+1)/2) (rawBits c) -
      (if 2≤r then except c else 0) := by
  let v := (r+1)/2
  let g := v/64
  have e : c >>> (112+64*g) = highBits c g := by
    simp [highBits,rawBits,Nat.shiftRight_add]
  unfold mode at m
  simp only [compactField, m, Nat.sub_zero]
  change baseValue c+r-v + rankHdr c g + count64 ((c >>> (112+64*g)) &&& ((1 <<< (v%64))-1)) - _ = _
  rw [e, count64_of_mask _ _ (by omega), Nat.add_assoc, group_rank h (v:=v) (by dsimp [v];omega)]
  rfl

theorem word_prefix {c i : ℕ} (h : goodRanks c = true) (m : mode c = 0) (exc : except c = 0) (hi : i≤1024) :
    compactField c i = (c &&& 1048575) + i/2 + prefixRank ((i+1)/2) (c>>>112) := by
  rw [field_rank h m hi, exc]
  simp only [ite_self, Nat.sub_zero,baseValue,rawBits]
  omega

theorem field_odd_succ {c j : ℕ} (h : goodRanks c = true) (m : mode c = 0) (hj : j<512) :
    compactField c (2*j+1) = compactField c (2*j) + ((rawBits c >>> j)%2) := by
  rw [field_rank h m (by omega), field_rank h m (by omega),
      show (2*j+1+1)/2=j+1 by omega, show (2*j+1)/2=j by omega,
      prefixRank_succ, Nat.shiftRight_eq_div_pow]
  have hx : except c ≤ 1 := Nat.and_le_right
  split_ifs <;> omega

theorem field_even_succ {c j : ℕ} (h : goodRanks c = true) (m : mode c = 0) (hj : j<512) :
    compactField c (2*j+2) = compactField c (2*j+1)+1 - (if j=0 then except c else 0) := by
  rw [field_rank h m (by omega), field_rank h m (by omega),
      show (2*j+2+1)/2=j+1 by omega, show (2*j+1+1)/2=j+1 by omega]
  have hx : except c ≤ 1 := Nat.and_le_right
  split_ifs <;> omega

theorem compact_even_step {c r : ℕ} (he : (c >>> 20) &&& 1 = 0)
    (hr : 3 ≤ r) (ho : r%2=1) : compactField c (r+1) = compactField c r + 1 := by
  have hv : (r+1+1)/2 = (r+1)/2 := by omega
  have hr' : 2 ≤ r+1 := by omega
  have hx : (c >>> 21) &&& 1 ≤ 1 := Nat.and_le_right
  simp only [compactField, he, Nat.sub_zero, hv, if_pos hr', if_pos (show 2 ≤ r by omega)]
  omega

class Codec where
  field : ℕ → ℕ → ℕ

variable [Codec]

abbrev field := Codec.field

def value (blocks : ℕ → ℕ) (x : ℕ) : ℕ := field (blocks (x/1024)) (x%1024)

def fromPair (b a0 a1 x : ℕ) : ℕ :=
  if x/1024 = b then field a0 (x%1024) else field a1 (x%1024)

theorem fromPair_eq {B : ℕ → ℕ} {b x : ℕ} (hx : x/1024 = b ∨ x/1024 = b+1) :
    fromPair b (B b) (B (b+1)) x = value B x := by
  rcases hx with hx | hx
  · simp [fromPair, value, hx]
  · simp [fromPair, value, hx]

def blockRow (k jb yb out j0 j1 y0 y1 r : ℕ) : Bool :=
  let n := k*1024+r
  if n ≤ 1 then decide (field out r = n) else
    let j := (n+1)/2
    let y := fromPair jb j0 j1 j
    let z := fromPair yb y0 y1 y
    decide ((j/1024 = jb ∨ j/1024 = jb+1) ∧ (y/1024 = yb ∨ y/1024 = yb+1) ∧
      field out r = n-z)

def blockChecks (k jb yb out j0 j1 y0 y1 : ℕ) : ℕ → Bool
  | 0 => true
  | r+1 => blockRow k jb yb out j0 j1 y0 y1 (2*r+1) && blockChecks k jb yb out j0 j1 y0 y1 r

def checkedWord (B : ℕ → ℕ) (k len : ℕ) : Bool :=
  let first := (k*1024+1)/2
  let jb := first/1024
  let yb := value B first/1024
  let row := blockRow k jb yb (B k) (B jb) (B (jb+1)) (B yb) (B (yb+1))
  decide (((B k >>> 20) &&& 1) = 0) && row 0 && (if 2 < len then row 2 else true) &&
    blockChecks k jb yb (B k) (B jb) (B (jb+1)) (B yb) (B (yb+1)) (len/2)

private theorem eachRow {k jb yb o j0 j1 y0 y1 len r : ℕ}
    (hc : blockChecks k jb yb o j0 j1 y0 y1 len = true) (hr : r < len) :
    blockRow k jb yb o j0 j1 y0 y1 (2*r+1) = true := by
  induction len with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl, he⟩ := Bool.and_eq_true_iff.mp hc
    by_cases eq : r = n
    · exact eq ▸ hl
    · exact ih he (by omega)

theorem checkedWord_eq {B : ℕ → ℕ} {k len r : ℕ} (hc : checkedWord B k len = true)
    (hr : r < len) (hlen : len ≤ 1024) (hdir : r=0 ∨ r=2 ∨ r%2=1) :
    let n := k*1024+r
    value B n = if n ≤ 1 then n else n - value B (value B ((n+1)/2)) := by
  let n := k*1024+r
  let j := (n+1)/2
  let first := (k*1024+1)/2
  let jb := first/1024
  let yb := value B first/1024
  let row := blockRow k jb yb (B k) (B jb) (B (jb+1)) (B yb) (B (yb+1))
  change (_ && row 0 && (if 2 < len then row 2 else true) && _) = true at hc
  obtain ⟨hbase, ho⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hbase, h2⟩ := Bool.and_eq_true_iff.mp hbase
  have hv : row r = true := by
    rcases hdir with rfl | rfl | hodd
    · exact (Bool.and_eq_true_iff.mp hbase).2
    · simpa [hr] using h2
    · have he : 2*(r/2)+1=r := by omega
      have hx := eachRow (r:=r/2) ho (by omega)
      rwa [he] at hx
  dsimp only [row] at hv
  have hvout : value B n = field (B k) r := by
    simp only [value, n, show (k*1024+r)/1024 = k by omega, show (k*1024+r)%1024 = r by omega]
  change value B n = if n ≤ 1 then n else n - value B (value B j)
  rw [hvout]
  unfold blockRow at hv
  change (if n ≤ 1 then decide (_ = n) else decide _) = true at hv
  by_cases hn : n ≤ 1
  · simpa [hn] using hv
  · rw [if_neg hn] at hv ⊢
    obtain ⟨hj, hy, hz⟩ := of_decide_eq_true hv
    change j/1024 = jb ∨ j/1024 = jb+1 at hj
    have eqj := fromPair_eq (B := B) hj
    change fromPair jb (B jb) (B (jb+1)) j / 1024 = yb ∨ _ at hy
    rw [eqj] at hy
    have eqy := fromPair_eq (B := B) hy
    change field (B k) r =
      n - fromPair yb (B yb) (B (yb+1)) (fromPair jb (B jb) (B (jb+1)) j) at hz
    simpa only [eqj, eqy] using hz

theorem certified_values {B f : ℕ → ℕ} {N : ℕ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hfLe : ∀ n, f n ≤ n)
    (hrec : ∀ n, 2 ≤ n → f n = n - f (f ((n+1)/2)))
    (paired : ∀ {c r : ℕ}, (c >>> 20) &&& 1 = 0 → 3 ≤ r → r%2=1 →
      field c (r+1) = field c r+1)
    (hc : ∀ k ≤ N / 1024, checkedWord B k (min 1024 (N+1-k*1024)) = true) :
    ∀ n ≤ N, value B n = f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hword := hc (n/1024) (by omega)
    by_cases direct : n%1024=0 ∨ n%1024=2 ∨ n%1024%2=1
    swap
    · have hlarge : 4 ≤ n := by omega
      have w := hword
      unfold checkedWord at w
      have mode := of_decide_eq_true (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp w).1).1).1
      have eq := paired (r := n%1024-1) mode (by omega) (by omega)
      rw [show n%1024-1+1=n%1024 by omega] at eq
      have v : value B n = value B (n-1)+1 := by
        simpa only [value, show (n-1)/1024=n/1024 by omega, show (n-1)%1024=n%1024-1 by omega] using eq
      rw [v, ih (n-1) (by omega) (by omega), hrec n (by omega), hrec (n-1) (by omega)]
      rw [show (n-1+1)/2=(n+1)/2 by omega]
      have ht := hfLe ((n+1)/2); have hu := hfLe (f ((n+1)/2)); omega
    have hv := checkedWord_eq (r := n%1024) hword (by omega) (min_le_left _ _) direct
    dsimp only at hv
    rw [show n/1024*1024+n%1024 = n by omega] at hv
    rw [hv]
    by_cases hs : n ≤ 1
    · rw [if_pos hs]
      rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
      · exact hf0.symm
      · exact hf1.symm
    · rw [if_neg hs]
      have hj : (n+1)/2 < n := by omega
      rw [ih _ hj (by omega), ih _ (by have := hfLe ((n+1)/2); omega) (by have := hfLe ((n+1)/2); omega)]
      exact (hrec n (by omega)).symm

end OMA.A079411.Compact

namespace OMA.A079411.Compact

variable [Codec]

structure Window where
  jb : ℕ
  j0 : ℕ
  j1 : ℕ
  yb : ℕ
  y0 : ℕ
  y1 : ℕ

def window (B : ℕ → ℕ) (first : ℕ) : Window :=
  let j := first / 1024
  let y := value B first / 1024
  ⟨j, B j, B (j+1), y, B y, B (y+1)⟩

def nest (w : Window) (x : ℕ) : Option ℕ :=
  if x/1024 = w.jb ∨ x/1024 = w.jb+1 then
    let z := fromPair w.jb w.j0 w.j1 x
    if z/1024 = w.yb ∨ z/1024 = w.yb+1 then some (fromPair w.yb w.y0 w.y1 z) else none
  else none

theorem nest_sound {B : ℕ → ℕ} {first x z : ℕ} (hv : nest (window B first) x = some z) :
    z = value B (value B x) := by
  by_cases hx : x/1024 = first/1024 ∨ x/1024 = first/1024+1
  · have ex := fromPair_eq (B := B) hx
    by_cases hy : value B x/1024 = value B first/1024 ∨ value B x/1024 = value B first/1024+1
    · have ey := fromPair_eq (B := B) hy
      simpa [nest, window, hx, ex, hy, ey] using congrArg (fun o => o.getD 0) hv.symm
    · simp [nest, window, hx, ex, hy] at hv
  · simp [nest, window, hx] at hv

def envRowCheck (k lout uout f0 f1 : ℕ) (wl wu : Window) (r : ℕ) : Bool :=
  let n := k*1024+r
  if n ≤ 1 then decide (field lout r = 0 ∧ field uout r = n) else
    match nest wl (n/2), nest wu ((n+1)/2) with
    | some dl, some du =>
      decide (field lout r = min (n-du) (fromPair k f0 f1 (n+1)-1) ∧
              field uout r = max (n-dl) (field f0 r))
    | _, _ => false

def envBlock (k lout uout f0 f1 : ℕ) (wl wu : Window) : ℕ → Bool
  | 0 => true
  | r+1 => envRowCheck k lout uout f0 f1 wl wu r && envBlock k lout uout f0 f1 wl wu r

def verifiedEnvelopeWord (F L U : ℕ → ℕ) (k len : ℕ) : Bool :=
  envBlock k (L k) (U k) (F k) (F (k+1))
    (window L (k*1024/2)) (window U ((k*1024+1)/2)) len

private theorem env_each {k l u a b len r : ℕ} {wl wu : Window}
    (hc : envBlock k l u a b wl wu len = true) (hr : r < len) :
    envRowCheck k l u a b wl wu r = true := by
  induction len with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl, he⟩ := Bool.and_eq_true_iff.mp hc
    by_cases eq : r = n
    · exact eq ▸ hl
    · exact ih he (by omega)

theorem verifiedEnvelopeWord_eq {F L U : ℕ → ℕ} {k len r : ℕ}
    (hc : verifiedEnvelopeWord F L U k len = true) (hr : r < len) (hlen : len ≤ 1024) :
    let n := k*1024+r
    if n ≤ 1 then value L n = 0 ∧ value U n = n else
      value L n = min (n - value U (value U ((n+1)/2))) (value F (n+1)-1) ∧
      value U n = max (n - value L (value L (n/2))) (value F n) := by
  let n := k*1024+r
  have each := env_each hc hr
  have out (B : ℕ → ℕ) : value B n = field (B k) r := by
    simp only [value, n, show (k*1024+r)/1024 = k by omega, show (k*1024+r)%1024 = r by omega]
  let wl := window L (k*1024/2)
  let wu := window U ((k*1024+1)/2)
  change envRowCheck k (L k) (U k) (F k) (F (k+1)) wl wu r = true at each
  unfold envRowCheck at each
  change (if n ≤ 1 then decide _ else _) = true at each
  dsimp only
  simp only [← show n = k*1024+r from rfl] at each ⊢
  by_cases hn : n ≤ 1
  · rw [if_pos hn] at each ⊢
    simpa only [out, decide_eq_true_eq] using each
  · rw [if_neg hn] at each ⊢
    cases hlow : nest wl (n/2) with
    | none => simp only [hlow, Bool.false_eq_true] at each
    | some dl =>
      cases hupp : nest wu ((n+1)/2) with
      | none => simp only [hlow, hupp, Bool.false_eq_true] at each
      | some du =>
        simp only [hlow, hupp, decide_eq_true_eq] at each
        have edl := nest_sound hlow
        have edu := nest_sound hupp
        have ep := fromPair_eq (B := F) (x := n+1) (b := k) (by dsimp [n]; omega)
        simpa only [out, edl, edu, ep] using each

theorem certified_envelopes {F L U f : ℕ → ℕ} {H : ℕ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hfMono : Monotone f) (hlip : ∀ x h, inc f x h ≤ h)
    (fvals : ∀ n ≤ H+1, value F n = f n)
    (hc : ∀ k ≤ H/1024, verifiedEnvelopeWord F L U k (min 1024 (H+1-k*1024)) = true) :
    ∀ n ≤ H, value L n = (envelope f n).1 ∧ value U n = (envelope f n).2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hword := hc (n/1024) (by omega)
    have hv := verifiedEnvelopeWord_eq (r := n%1024) hword (by omega) (min_le_left _ _)
    dsimp only at hv
    rw [show n/1024*1024+n%1024 = n by omega] at hv
    by_cases hs : n ≤ 1
    · rw [if_pos hs] at hv
      rcases show n=0 ∨ n=1 by omega with rfl|rfl <;> exact hv
    · rw [if_neg hs] at hv
      have hl : n/2 < n := by omega
      have hu : (n+1)/2 < n := by omega
      have dl := (ih _ hl (by omega)).1
      have du := (ih _ hu (by omega)).2
      have hdl : (envelope f (n/2)).1 < n := lt_of_le_of_lt (envelope_le hf0 hf1 hlip _).1 hl
      have hdu : (envelope f ((n+1)/2)).2 < n := lt_of_le_of_lt (envelope_le hf0 hf1 hlip _).2 hu
      have hshort := short_envelope_rec hf0 hf1 hfMono hlip n (by omega)
      rw [du, dl, (ih _ hdu (by omega)).2, (ih _ hdl (by omega)).1,
          fvals (n+1) (by omega), fvals n (by omega)] at hv
      exact ⟨hv.1.trans hshort.1.symm, hv.2.trans hshort.2.symm⟩

end OMA.A079411.Compact

namespace OMA.A079411.Compact
instance compactCodec : Codec := ⟨compactField⟩
def fData (g : ℕ) : ℕ := (if g < 31 then (if g < 15 then (if g < 7 then (if g < 3 then (if g < 1 then 0x5745656dd562dc565556d545b1d646c754536c650c6c6d9169654dc6d314c7546d2d456974d55574974d46c765ac45c76916dd2dc714652c65c56d8d56c4d525400de2f4a0204600fc2000002be2c748d547634c760d75c76355474247556955646d510c558c4b4c65a5dc656d16c554dd156d94c74641d6115768d451d0d5474c44d550d5c16d2d45d4d51c64753ccd42d0981e0580f420000028ef56c4c5634dd50c6c4c456da55550c6569544d6464748c5d90654a556d115636551d6475304d76d25d65516551556a555564474d465d34c56d569654a47454b1d3bcd12d0971ec5c0f41f0000260025c64697154917658d634d5c176365560d4b75454d96d54db12d54c554d4474251a446414d54c4634d506b075434d52c4d2575460c74462d48c125507684516c388c5294851a4500d0180000231e44554d54c4d547560d4c658c494c454c46450dd54b6ddc65d748dd496d5555625d6247558d5657546d4d45b717457556c65d715760c74974d54ad1d4c55655693e4dc30ca32086210020000020255646d54345658d55718c695745855146a54d434c65b647636c4d465c1b4c5742c7458569454d614c5915652d5506d1c7630645754d25077615244d558d512d453a0ca2b88f1c8560e01b00001d3d56854d25c445750dc5468d5565c636512dd61746476545436d54c71431c4c6c1c651ad44dd4c6171d645d56857550dd5c4c4c6350c650d62544654c645d851653a0cc2b8901d0560d41b00001a555744554954c565c641435548c5548d545634c4d1c454c18540c6d185d1ddc6dc6dc65b654d74c1c6c71d2d47554dad576556975456c6d57146246db54748d5463c4d42eca1208610f81d00001764c554471d0514a554d254d54b65452d434d5614c185d44d446d0c494d474c550c4764651d2460c74c63546d8d654c1549651c494d65b075634c5d4b074c65495237cc529c8d1c8570e81c00001485554646d5554c4b558d554762d5c52c65254ad44c54d4c1d0d717425116574568c558c6c4d641c651d6054944ac5651c76dd74576476c196d4d25d15d76c71da53c4d32d09a1f4611142200001194d74554c1d54d65c5d6c46414471646471748c5495548c5255124746117654146d54654c12d6c4c65d56549465451a5c744d65565ac4c4d646d434dc1ad46c6d5398c62ac911e05b0f42000000eae1d4c752c65c14596c58d4556454da55656c51562564748c6555ad4d7555563744d46d74576c765c55956556d756c60514525516548c4c4c4518d55425d48c7653bcd22d0981d8540d41d00000bbf6548ddc5354646d65196c7474d65c52dc558d745634d55c659654b06596c556b4d51c568c4c706d4d715d5634c769457635556565d6dd164445145a54c61148c3d0d52d4951d85a0e017000008cb45d61546575d4d54c746976c6d36c56d4d56d554456d56c4d544d5555646c554952d47496c4d74c554c7547563540c63454c14462d4505774da575556d9717453dcd82d4961e0590f022000005d45706a555694c546c634c6465256d25c6464754d5484651b062551425d74d56dd45a549514d854945454354554d491565ac46551654906dd655d5c6d04d2448c5388c52a08e1b8540e41c000002f20dc465956554d4c554d4756b74dc44514d634d6556d156c4dd4d5b4506574d76c74b5156570611d7565516551425d45146314da414d4dc565b4dd51d2448d7473ccd62dc981d8570f02000200000 else (if g < 2 then 0x4d68554549654b142464615505554d49454c454b16c4c54c52d5464547494748c65565516955614c75176347690634d5435c49654d0d156114d25d6525514d45370c12a08e1cc560dc1c00005ad0c52d550c4d44d534446d8c644c6548c5546a47464563056a51c61185d76c176051b4dc6114a4718c47625c4d55c45947616d1565491635465451a5c714565b6437cc32a48e1c8570e41d000057f145625555ad454dd149554d0dd0635714c445554ac1da465655624571d74856d4c534d654d5474954c65d55474d6c1d2d47585715494c1b4d442555c4c18576553accd2c4951dc590e01b000055060d54d647460576d45125546d8d504d55d5742d4174dd4c4ad19706574c768c755454c56ac71745d7145656d58c645574d18555254d56ac4d0c6d542dc1554ac43b8d12d4961d8560e41b00005218d6d12d57474c435465a446c6d58dd585550745d6c52553656c6c4c7547494d61554c6dc74645556b4d514d17176c463655c5c6c7116d4d6354d55454c5da45443d0d52d8981e85a0f01c00004f24d65c46d1556a4658d5c714546116d16d0645c656d563454474c4d6c511c6d45656c1554dc465ac65c5d60c544d25c6550d644b554b6c4db14768d54d653076ac3b4cf2c4961e05a0f41f00004c3751d60dc5576155425c6d4d94d448c5c4b706d558475446255d4ac550c554c4c5dd8c65146254d764650c554156564754b076d156465557646d45a54dd74255553acce2c4941e05a0fc200000494cd4dc534dd56b45dc658d456d0dc769704d0d6c756b185dc4654d50c754d659474d2c7554c46c4dd1d585d1455761752d6d35577459654c7568d5176d54d54955400dd2f89f20062108200000464c6dc5654c65ac6545ad471646d56854d5552d4da5c55617576536d5474dd6d5176551556d55568c454db049060555494c06d0653506a46d3451246c654d4549513b0cd2b88d1a84c0d01a00004360c6856b71476854569516c451d4c14c6dc1254d254dc491485c62554542c654c50d55540c625d6548515da5506596504da54d65358d56a465255454c556c451b4378c02908b1c0560e81b00004082d645556316c4c5754d54c556975446d44476b7156b1c6c62c74c55c6c4d565d195564714c7554d0d45c6316965d143546b4565a465c5542ddc52c5576c4ad5713d4d62e0991e45b0fc2100003d8d0d516d56174c6b1d65545556c1dd4d8dc636554c6b4471a46d4c75635655556a41d0dd55c56c62d447165b4d754ad44b74465b45d706d4549716c4d4712d45c63dcd82e09b1e85c0f01e00003a9646c5356c4dad55548dc765c4d14d7506a5d4d56355254565434557615463457653160d6354514dc5476ac154d54d655a518d4d4d25d174c75474ad47476915563ccd42d4961e45d0f81f000037a325c554d519545765a5065547437644748c634dd40c4d6315c6504d6557460d645565a5d5474b54647547696c5754c55b454d57436d650d55d54c4437655451d63c0d22d89a1f85f0f41e000034b3c6c46dc76c646d34c455574c6165554b65d54d52d456c5552dc6c4c715a56d6546d15a5557452554add74c65a5dc55d65757154b465c1dc62d542d0485c184473dcd72e4991e45c0e018000031bc4146a5c54491636c458542d74576255125c5548d558c45c5654c458c130646d04b644c495c6054c54c6b156314d45576456355556914916545554d1546464769368c0290881c0560e01c00002ee2 else 0x6b04ad54c1c6c715494c5155634d655431ac65c156c5556314c451b74c6d2c654c65718c4d05194517456c4b56446c605146d8c5244c6554658446510d655651374c0290861a44f0d01a000089b563454d74565445ad44644d615d8d474c658d58d5555d774b576d4c456db4575577635455c5d6d256d55195c7415658c76c765b4dd185d5464706d56d4d16d65c404e331ca42086010420000086b4476b1d4651146a5c65444b55d4c74c6b1d4d5641ad5565562c6d85d54d25c1ac1774db4c45ac71c4d5462d475c76c715d60dd5d3646d6d46c7750d4556d7174c3f0df300a120c6410c21000083b85706c6d4d45775556971c42d436d6d356574568c53646d5563455c634c576d0d534d458c6b4c714c158565695345d54659654c65c655156c6d49556d56d512c73e0d72dc981e45c0fc21000080c014d555654c654b5156d18d55574562d45716c455156c6549154ac6554dc524655545c46312d154c45594742d518d51d3074255474d65074355458c4d4b6444dd394c82a48c1c0560e01d00007ddb14654c6b4d54564707685654d744dd8545d60d4552d56954636506d54d5a46456b12474d436c536555c425c656c57125460d54db15646562418dc55314c6515639cca2b08f1c8540dc1b00007af455256574c125646356d0652dc130762463456c6dc644d64185d546a5458515254743506b446d4d2dc1b14dc742dc1b4d41ac6585c145695465494c4d65646319384c52a88d1c8550d81c000078136d5d1455ac06565685c6518dd15306d54d5456d146156d8548465513544745b448c74d51d6114dd62c6a55518c65c4c75548d549174da46551565b46d74555633a8cc2bc921e05a0f420000075294d45a556d2c6452d475435246565446517542d51434517658554d714c4657549134d465544c4c1d8c6c4db4465d645c6d7704d5456d16974c64561716d4651693a0ca2bc931d85c0f41d00007241657454c5dd8549714d65465d45ac574d45c46319577454c704d6d544c1c6c61554dd1d054d2c4d2555d40d74546d85514c65c145b52c4dd14d456155745446513a8cb2ac8d1c8550e01b00006f57d36d076c4c4da5647696d4c74542455631c65d51c656d54ac5746245574d514db55549706d2d06c7770565a5695574c4255556ddc554c55654d14d51d524636d3d8d72e49a1f05d0f81e00006c6156c651c4b5460d4c65c56514646d55c548c6c56ad1b4518554506565a5c4549165c65556545465d2558c634c7514c6c6254c658d554dd2d169454d45c65d44d1398ca2b0901d8580ec1d0000697b8551a55569168d506147496551a551658d574c6c6d40c7556356c546d446571a5146a46c6d854d55056d54c52d5656c65144a5c1ad47154ad46551654906d5c639ccc2c0911cc560e01d000066944561565545534c65456ac56555c646455314ac62570743651345148d56460c4b6562465156564758c7496545748d4769518d6c6d595655c755d62dd45d576dc43b4d12d0981fc6311023000063a76d554d5195c4ad56c56d94d5617149576d46354d6dd114c46dd4516171c6565c55d4a554d4d55584654c5d85d76c1764496d4da55765158d5d55754b6dc58d573fcdf2fca12086411024000060a84d316b6547074db6568d55d5c4c5574d65ad519474d451d25c6d0d65d454c4636d44c55856d64654d136d46d345d616d4dc6c6564754dd4c65d157636d454b553f0dc2ec9d1fc621042100005dac)) else (if g < 5 then (if g < 4 then 0x65854b5556c6d5654d94c1c4d758dc6d5b6dc1d76b5654c65d54d4d4c744d75d655455576d46c71a5549576d0d54d55745518d454dd1c76c6d546d94c56a4755410e4310a11fc5f0f8200000b8718d554654d554c6d5631c6d446b54c75748c4d54241da556a4194d5d5d2555654c57165156d964546d5565d2d5454c5d476d714d94d44c1c45b6d4d56c714d54c3d4d62d89b1f45f0fc210000b57c556c718d4544774765a56d5554d6d2456dc56b163547496dc7156b6545b707654c6d45b1c76a474965c651d25dd6d135c4dd174954d515d48c68d58d5d6251553f8df2fc9e1f45e0f41e0000b27ec4d5525546adc1dc7457194dc476b71745c14b5554a55544d4c685c7455c4d51495651a57646c556571c74c55ac655694d65c65c5164574ad54dd45154b063453ccd42c8971e45b0ec1d0000af8bd56d4971c654c4d615a545c4d7160d74c714654c6d0c75462c5769714c60d565855565c6d4d6471315768d536d41c4c54644d55965c4c456a44ac55556c1ac653b8ce2c4941d8570e41d0000ac9d2dc458d516c554c516c4c56a57154c6585d1c4256c4d4d514d246957542d552c4dd04c55c6517454d754658ddc505744d745db4c4c6c456d25551dd4c5694c653b4d02cc971e85e0fc1e0000a9b0575454c546d1c742c74357656855244dd4d55554d6c743049516c65dc706d4c6254460c5758d4d5c48c7140d65adc55314dd1c485d51c6456d2544691da551453a4cc2b8901c4550e01c0000a6c76c45c647474c631b4748d548c56456d05645654b4543545417554b655456514d25743764654555d4d704d645352dc544d58dc1ac454d591685d54c4d4d318d553a4cb2c0951dc590f01e0000a3de46512556d356c4516dc14525c754644dd1c615476d45a5c18c6d1da416c6176545455760c7444651a5c6534c6d55494c431763554d8d444c6dc445964556d15c39ccb2b8901c8580e81e0000a0f74c656d25c58d1542d5616556c6c4c535452d4d564714dd485568552dc56175496c4c4745076955485c74518c658c63554d65244d644d46c7056d161557654dc53a4cd2b8911cc580ec1e00009e0e4641c62dd74314dc644c635165c5543744c625c556c74c6dc55c56c52576c18d75634d540d45d6518c6d43744d56c74d4145a5c744d52556dd548d45a465c6553c0d32d8981e45b0ec1f00009b1ec6558d5d45446d8c476d41c4952555d625c62c4975474d45c706d34c4563654d7516c1c74d914c6c4d3469454d2d18554dc169158c656d054b4c707562d1152d3a8cc2b8911cc550e41d00009834c45c14d1dd8c474c646a555c456c65d34c5549465744b4c714d74d35074547459548ddd50d4c651d576054d7655153456554d71147656c57554d6465a555074c3c0d32d0971e85b0f41d0000954456ac1da5d154d46dc1db4c650d60d1c76b657515646c65d54c434d616dd44c65347762518c56c6455749454c654ac1556944c74c5b4565ac06514dd945454d4c3b8ce2c08f1c8550e41b00009256145746254658c744ac654918556d148dc1c63544556d6144d525076255b451574d245714c52d4565695ad455460d1565c556c716c45d25506d4585696d1545c0384c72ac901c8560e41c00008f756d8471255545656d0d474b074d8554dd14c6356504d56556c4d54956c46555254b145856544462556c1c634d4d0d516c6315856c74c46316545506d4551d656438cc529c8b1b8550e01c00008c92 else 0xc556d5451b4c4c635453154b6d54d116c748c6c7714d51d7694c496c4d556b4d7654654d594456d5655ad74576c4614c1dc654c7564474c71745c546c5644d363d4d72e8991e85b0f01d0000e72fd4756d8c65454646556d8d574774a51d25c5a555143545c7496d54d15565156114c4605d5754c4c74d6b14554b1540c717436d5651d462dc4b14476b647651943b8d02b8911d0580f01d0000e44151d4554554555745540c55c6555d48d5652d496465c546a44dd49125d6504d244dd48dd563517496464462476c4da55477658c6304c6c565ad555749474974d43a8cd2c0941e4590f8200000e157d4c7160c748c574c652d5585c756536c4c4c46557754c14556d74946356565564755694c4574556d1a5459474d0516d44d2c4dd4d5d4654c6a476545c7636c763ccd62d89a1e85b100210000de64855169145d5143554d05c71435d4c5556255b6418d65855145c4d755574d4c63555485d1c60c4d742555c6c1ac454d31ad44c54dc55b45c646d4658c6556c5563a4ce2c4951d4590f41e0000db7b144c456c4596d0774b4659465d5125c14a4475656965516569544d6540c5456dd36c4d64646946241765446d85c4d641d6574655458c6c56246d51c749744946390c82b08f1cc570ec1c0000d89754c52dc554dc1765906465d1dd8c65ad554625565146dc6dc1c56354c6548d46555d2dc1a5c4d5152554354556d51dd4c6576477696d494c196d154d46575d543d4d62dc991f45e1001f0000d5a2d1d62545d45654c1c4c74c6555c48d71c6569755435545ad544c7455176317637544d707434c5d8c646c658506db465c631c6d464556576455616506d54d8c543b8d12cc931d4570e81c0000d2b4b74c455615d6c4d65196dc691d2c6c754376476255556b454c5695d4d4d4634c558d4c48551763456144d75717605454d55254c52d46554b14d54dd5c45074953c0d02c0911cc570ec1d0000cfc446dc65d511c74357614437654d254464776c6314c657556c710d6461654b07436556c56595d4a5dd1354c54ad56545912d6d454654d5494d6d36d545254d47693c8d22e0971f05a0f8200000ccd24dd4d1d54c434c6c65c4d658c717694d65c6519585d65546d4c4254547694dd45658dd4d3585d55b4c62d55145585556d47465d6d46d9714c655d74975456d313e4db2ec9d2005e108210000c9d943656951c7496c7456d544c1c562d497154a575469654d54c4459554d7424534d65c1d2c63174304c614c6d556548d514c6414c5d1442d4d560c6c484525154d380c2290871b0500cc190000c6f951256c644d056c569646a5555354c6450d56d1241d650c4c69744576c754656a45246555d054c706512d06dd5645454dd1ac1655657451d54adc17614c634d07394ca2b4931cc590f01d0000c4144c4d1457196d4465a465a5456c451d55634d45ad568515d62c48452dd448c5476d96418d658d534c6540c1d6d544558d4c14c4c4c5454d31490605c6b544d4c1378c2294861b04e0c8190000c136658c7456d11463454dd07562574611434549558d454c46562d55474c6460c516c55435254d54b6476247145764762555d485c50c755641d6246d56c54565c55838cc72ac901d4570e81d0000be5351ad4d55554c651d54c52c6165c5c4c546d5506b14c74916d8c54c4641d46946c54485c525c5d445574244c7060c658dd1c4247654c46b546314c5646594654c378bf28c871b0510dc1b0000bb75) else (if g < 6 then 0x4958d5c55316c4d547562dc50dc474d4d55d6d0d465c644d61746d8c616d654d585d1947496d1574c6c18dc4d646c558dd4d25556554b462474749465907694d3c8d42d8961dc590f01d000116104da55556c47497456d8c774c7436c56d56c46546d585555ac4c1d565d52d455dd4d56d51a55d0d54d345d557436d646dc5c61745d56345765d8d616c65696556404e2300a220862100200001130f45d2554d4da448c56d436c45c7655306c74d55c74d054b56d4251da44d446d25c5d43744c61706d45454c60d48c44d946540d5054d25c54c6156306546516c64380c4298861a84d0d01a0001102f48c461544c4d44d62dc48549465965614654d655554c0768d574c4c55495456a5185c143651a47148c56b74c06d4c76365c47543064651ac4da474c52c496445370c32a08c1b8550d81b00010d5365446b1ad51647696d54d4654531d625d554576d5512d446a46d25c1658555947484658d4c6965d5195454c6c1c654c559456b46b54d14c6c5565945077695053accd2bc901d0560ec1d00010a68d540c145ad5245456d56958dc4560d5554545569718c65444d156a5185d45654846357148c4514d2c547430641ac655585c46244d5a465d456c50c60d468c71736cc1288871ac520dc1c0001078d644addc125d12465246d54c14ac4c654c514c4740dd5750d65d251846344d246c5465065c65595556574434dc18c6d4c6b5065d4d48555d0c5476d42512c7506380c42a88d1cc560e41c000104ad54da5546c56d1da555914585c476c74576c635646b65491c4c706d5685654d554636c5c4c545634d4561656474d6510d512d6594c4c6550c45691456d47525c13a8ca2b48e1c0530dc1c000101c374d704c654d4514655554b646d304c76c65184743744c4c4c6554d54d1d14655654a5549156dd4c65c6569474b4d4d16d54c6d312dc556d4d5560dc6d94dd5543c0d42d89c1f860104210000fed3c654d76c474d51d25d518c765655574d54d436c768c7558c4d749544d65d06d8d5c545db4c6c65514d25694d5768c755644c6d563557452565b44b65574d25143e8da2e49a1f05c0f01e0000fbd95d4d51c6d5456352554654576c6365555548c5b564494d65256847458d16b7456d462c497546576c4c710d6563554565c55a4556dd452d4c65856d1b65c5c5653ccd42d4981ec5c0fc200000f8e663525471c568c746c75463556570634d6544574d5b4c15634c63574568dc5554d74b554654d514b476c6d155494d6175c576374685d646d25c6d2dc1d65c65493dcda2ec9d1fc60100200000f5ef6d45555655c4516d0dd57554c1d74375654914d5d1c6d906a55d747760d5d34551d0554c4b5749060dd5d565ac494d5d15c42d456dc5b1c6c74d1dd4556c55d43e8db2e89d1ec600fc210000f2f55762d55145774b18476d550c658c710d47763076555605c16dd3060d5d525544d574958dc5d4956d0756556d43554c6dc556c5556585574455c655c7495556163d0d52e09b1f85c0f41f0000f001450d4d46dc65c4d63525d5c554c54651356555634d549514ac74d4d8d5c5254d458d6c4d44c5ad54d743565445a51dc4d71dd56b4c655658c6c74d456dc430653ccd52e09b1ec5e1001e0000ed0ed55d85d14d0d4c748c4b74dc6d8c4455d11561196c6d65561707496c17658dc14d454d174654d51c74c46d845365d1c654dc4d616c50556314c46dc454d451d03a8cb2b48f1c8550dc1a0000ea24 else 0x6d51d65c71c4c645ad744d49456d54d4635625556d46d34d456a4645636d55468576a5515c654d544946556d19644574b7156b06dd14954754c1adc55c68d5c63d0d52d8961e45b0fc1f00014514d54d4d54c6d16175474ac76d45636c743154ad5556d0d7056344c654d7146585d771765161704c646d8c1da465c7658d518c5745d7455c4b4d44d6550d7446253ccd32cc951e45b0ec1c00014221c715696d4314d34d174d558474d455552c6d4374c554d6518d458d47074d706465c45956554654c547685c6d0c46d55554d4c535646471a5076c4b56d14d4d163b4ce2c0921d8590ec1e00013f3451ad45474d556554d5d1635c4d4c65374c4768d745749755614c558dd55854c6574655d4596dc716c545652c6555a5c475656146546b565646d1694d4d2415653d4d72d8961e4580ec1c00013c3f4dc5c7762d455b062568575474c7168dc1d74d85d5d84655694d45646d4dd0c145c7556b51d48554c4d1ad504da5512505644d574d43156555d4c449157697063b8ce2c0901cc550e41d00013951546449744da46c6dd58c4dd6244b655495474b44d57168c565a54563154257465576476c514c0742d74d256571c456c52c14c4d5558d65563147496d1549646d3acce2c0921d85a0e81d0001366615614c6c1d256c4457656d476916955565c44304c77625c7546d5156d6560c6171548d51db1745b6d04d65506d856dc625c47569145257454d56d558c5c4c7463b8d42cc961e4590ec1f0001337845657451a5dc4748c704965d6da55185555658c7691c4d46d714d316d51dc4d6474605dd69557654351563654354dd464552d54760d5c5654955ac74d54c710c3c8d52dc991e0590ec1d00013086574d54ad5d652c74ac06370745c14dadc155491b65646d1745c4c58d51562d506525d4c4c5554dc1d6414dd552575568dd4d25485744da44ddc165c4556257643bcce2c4931e05b0f01f00012d971d646d35448514c65d8c652dc5545516c4d46977654d2540c5c4c65c6d546d46454654c714c4765d4d416b646147654256d64706d14741641b6d4c64774855553a0cd2bc921cc560ec1f00012aaf65431b15748c514c545d656d8d4d518c47562450c515436c754651dd0d748d51435251d4516c74d451c74b454965165657456dd0c544c55c6144ac4dc717614d39ccc2b4931d0580ec1d000127c87165c148c5d94d7695474d43554b4d44d65145b4c76c65ad45c6d5191574c65445b4c74d8dd06d85c4b465c4c55431ad55c1c6dc65ac16b4c74c65d65556d5173dcd82ec9a1f45e10422000124d156554d4855697146d56b4c55a5d16d551b15436c4d965c55c654552556d5558d457625455a565565c4d645a46b54c7652d4471c6dd516175c4c4b44dd4dc654a3d8d92dc991e85c0f41e000121db47545b4d46d074c7156555854554d1c4c5b4c4958c6dc654d54975565c45694d15454c6b17425d615765c6257546565d518c65c49765695463545c654dd685dd3ccd42e49b1ec5f0f82100011ee8d18d55474a5d5546c654c76c496c6314dd8c4dc44db07562550637456c4d0d44d4658dd5d856c154d5c71456c1c654512dc714d647154c6b17655554c456d1653bcd02cc941e45a0f41e00011bf9659574c76c1d54d1d64745d74351c4d6c525dc15635465ad658c570654d54b07697174c4974c61556247076d45d25d634d65d4c6d5c12d6d46545c46d146d1c73dcd72dc981ec5d0f81d00011902))) else (if g < 11 then (if g < 9 then (if g < 8 then 0x55c4b56d4d914c4d6c630561564651d6454694d7077485d70651455d0c474946549443140d5446c4495244c1c4c717436c5654c544c544c7556245658c624484360b92747e1944e0d018000173d8616d454d54d654c44354c5494560d553654c4d1654c463545d8c644da44c6d68c74c4d56175457644d0c16d4154a512551a4644d55855d4d05c65195d54a56c4384c42a48e1c4520e41c000170f737564646556345458c6c4c6d8d450c64697056a5d50545c7435846555742c6554db5476d0c6565d14ddc1631c6d4d535555634c704c62c4d44596c4d6463456d3acce2cc951e4590e41d00016e0c05c6545651c655656b44964555654d512c654c616d145b44c4c56d6585548c65d06346c454d75434c556d5650d54476554306344d716c645255554574456c745390c82ac901cc570e01d00016b28654c63554ad5158c6dc455654560554855c435c6510c646d6c4d054944596d46458d456463125549754545d44594518d5548d56c6318c1c4c7445a50574a45d4370bf290881b4530dc1c0001684cc7056b54554d50d4474a4531d748c51c434c474965548d5544ac06d1ad565254adc5448556444d36465544d4d54446d55585c5b516c63706468d617154d54c6538cc62a88e1cc570ec1d00016569076d0c6d4c71c456c56b13160ddc4605c145c6d45634c7448dc56255944ad46a474c1576475846d4c6c55b6c65456dc71457156155d48d544d56c605c714c6dc3acce2c8961e45c0e81e0001627e4d9646c546d5196c4ac1d56117646c634c6a5c474247554c4c5347634c65491c4d25494c15634d476554d5456d48d5194654c7148565c65d456d1557497465543a0ca2b4911d4590ec1e00015f968d654944c555685d45634c658d554451dd4c516d4d4625d714c076c5558568d715625d65c55455176154d58dc54d65c559556542d1365156555549555654d1d43b8d12d8951e05a0ec1e00015ca8b745654c634c4769445746d15760dd5556465549558d45746b14c754a5c755454dd5554d254d645d434c476d05c7646b5945c75b174c654c6d4147743185d1c63d0d52d8991e85a0f01d000159b4db4425d764558c6556d185d646d5554c74d185c5556d4b5364605c6d4d2dc1d4974d06dc1565596c49474d2d4d246c76c516db455134d6c4646d5946c4c651473ccd42d4951e0590ec1d000156c16d2c1455c557654c57494556456dc4c716c4654dc54635460c5565574d60d7458562576d0614658d5707494565d4d50d55d4c6465c168d4d8dd4453647156b643b4cf2c0941d85a0f01e000153d46460d6556c4d0dc655631455556ac771855545d8c6444b654915d6565b4d55560d6d854c654d4545856947485755754d96545d63476b64560d417749465707693c0d32d0981e05c0f41d000150e471d45765555d2dc65145558c65a565154d9715425d45ddac696c53068dd456d0d54d0c14dd554d974d14545557636556d50551d6574dd136d446b1c646556d463dcd52e4991f05c0f81e00014ded4505d74547696d4465546dad45da5c1255625755254d4d35574c4b6d54d5255765634d56c154d750c74d6dd0c6474d65dd424654d518d1c4c4576d43457655543d8d92e89b1e85c0ec1f00014af7594568475568c1c54b6d45c4c6c48c6dac48d55744d1c56d714475ac476c65c546c63546a55d194765d4c744d63655491dc6246c6d85d706d516585c1d2544653bcd32d4961dc590e81c00014808 else 0x52554525d54c65697446a44b5745854b455694d52d15615d5485718d550d504c65da50616dd4437544c6c4c4d1b465d45745646b1d45164716c546c74b714d2d3a8cd2c0921e0590f41f0001a2eb46563514d7076d974c6556c141756d5451dc6dc7145545685d48c1d554d76c658d4c4c7546d5076d710c65c1d654555a5d658c6c652416c6a5c54d776257154d3d4d52e09a1e85b0f82100019ff665450507694d46d4555685d44dd2d4514b565565d241696d4d247156c56d51474a446917635474c747634d60d4c6418dd174d525616dc15d634d45945562c5713b0d12cc941d8590f41d00019d0a61654d6b056569651d6414d7194d148c765ac4c515454d31ad45496c4dd4365c75846314c54c4dd5d4c71646551545a54946d8c52c4c6dc6594d4d254d5449543a0ca2bc921cc560e41c00019a224da554c7545506c655154dd8c7056315634d074d0d4b645d255174c4631c6dac434d076965549654376d04c1c6c6456354c7156d534c6dc4c56055b64544854d3a0cb2b8901cc570e81b0001973ac4d5469716a46585756455d6056c451255154b55244c657655654555d64646d12c654465c5560d6356474b06345574c545614c6554d06d94d14d45c6d10c515438cc62a88d1bc530d81b00019457d755496d435c4d748d444db4552dc465c6418d4d4d5747562d46d15b14c755485d6d4d31c6506565c5b4d156c514d4574745c5655c65456585485775d745714d3d8d52e0991f05d0f82000019161a54b4505742c71ad51d2dc625751574d85d5dc65ad5184656c4b65659716c4dc652dc1d75455574d14d46dc575254d8d4d617755631565354d56d34d56d455063ecde2f89f1fc5e0fc1f00018e66d6d455d45585c5556d8d756549456463156b4d5595c4c654d4d8c6d745494dd4dd254c4914dd5557748c614c77074d8dc5b4c445d74c68558d546465c5d4c5153d8d62dc991e4590ec1d00018b70c74c55574964654514ddc655474ad555d65555a5574916244d634d54c5646d84565c191774d554465556514d56dd0646555b142ddc62455d4d0d455ac714d5d43c8d42d0961e45b0f41e0001887e650dd7565545c4d556b445a565d5634c534d55c63156556461476dc4d516c454d1d0d754474d1306d651974c7646054b718dc55dc56d518c44d565b7556c4d513d4d52d8981ec5e1002000018589491634c555561754d1549714d4d8c715494d65dd85dc46518c6c6d55656515ac65ad5c4dad55456d25c6d56d4da47556c71c7561754d57415a46d54d2c4d25dc3e8de300a1208600fc1f0001828f496d5525c46dc6450d745d6555d2554d6d250655d4454b51d65545d5557655554d54d71c654d5d8545c657474d51d641d306c654574ac547436dd1dd25c4d5493e0da2e89e1f05c0f82000017f9747646d6d50d653456d056c6594696d516175c74ad54d54c44b65516171c4d4c6254db745554c751760d4c455d756254351d7494654c50dd457654b45556d4c5d3d0d52dc981ec5b0f82100017ca3c4d45114d516c4c4c6c647554b4c74a46d45a5c65157437645d4a554add5476c4dc52d4c6d574152dc6585c16d365c494617476c6d85c56b45dd56556b1c6dc13d8dc2f89e1f86010421000179ad85c4d745b74c556c75c685d60d4d55654d60d571576d2dc5754b5717636d158c165c474d5365c563456d0d576318d455615476c7154d4965d5569647494c65ad3f4dd2f49c1ec5c0f820000176b0) else (if g < 10 then 0x474c654b1456c76474146dad570769714c45d652d54d65906354c657065c54c525d44d970769154241765556d4d504c563546585555d490745854d45695857443a0cb2ac8e1c4550e01b0001d1d4c1696d4d51545554d4965565c6d10c45496c4d53145165c6c169174d51d54525d5168d51d4574748d645474dd04da54476d145d605c6d7431564494dc71458d53a8cd2c0941dc590f01c0001ceea8c65c54d4b46954549656554c74965c554c6550c55246d40c76a456d95c6d514db4c154d516c644c54d7506d6d460d516536c1ac6c658d74d646d5c4dd4c61563b8d12cc9a1e85d0fc200001cbfc5c4da55563754c4644d46c6d85d7056a5556d51474574c4c653056d4c7571742dc62c570495644d5565d54c549718d454db0765765c44918d1d56255c6dc1c6d3c8d32d4971e45c0f8210001c90a56d414556c654d56c657654c4c4ac76c644ddd0dc6d40d55c454d42d45b706d45154db04c755694d51c62d56c56b196557168c65345c75d6254365774d2475553d4d72e0991f05e0fc1f0001c61565a50657558c56c4c558d65c62d7554165c55565d1d16554631565ac5345654dd14a455637156154776d0d4185d4d54695256c654c6245554dc14d14d565a4653b4d02c4921d0580e41d0001c3288565ad517451d5a5c14537474c6a570749647585446d5d4625554d634c74494745a5d7154d55d4c45148c6c55756c5654d4316456536c5635465496d43654d633bcd02c8951e0590ec1e0001c03965d14c6543154d85c74c4857656c6354d451644dd696576257165d44dd4146556d8571ad5706054da44d44d7634c65ad4191c56255c6474d1542d5d0d50dd0613accf2c4921d0560dc1b0001bd4e55d644d4635576d56444d6556dd244c4d5465dd48d555655714444d7554d644c6b55d4d615496dd455a5416d15d4c6d465d42dc544c4654c6562c71647556b703d0d32dc961e8590ec1f0001ba5a6d4c4545b74514d5156957076d0c62d575c6c4d60d4505dd1b476d5457145a5d5314c74585c6d54605d65615655625c1c56346c7416d1d0dd154d6518d56d4c13c0d22d0951d4580f01e0001b76ad54d55176d545525c74c1c4b44d5554a4758c761651c6dc556246556d1651574571b654768c6c1c45196c5d654d5494c6b554c65d544c156c757076d4d44c5253c8d22d4961e45b0f41f0001b47846d2450dd55455c76945c5b4c76b714754c549654d55695697445745256965dd06d156c165c1d646d54d5525c525c6c1d345d18d4d56a5d06594d16d57154d553d8d82dc991e45d0fc200001b182c4c5574475ac4745454da50776c4634c54574365c5560c54ac463745696d5906d456c7435154c451d6d46dc52c1543542d5d47646b516c4d25d554571d056d513b4cf2c8961e05c0f81e0001ae95c654d6855125557615d42dc74644dd4c71c6464774454dc4d6450c457625144755634542d1c762c4611c4916d7156d0d5c154944dd454d854d51c6d5644656c73a0ca2b08f1d0580ec1f0001abad04d506c55b646dc4ac4d4651d6c545562dc745625545616d446545659756c4768d45565116d04c6d4dd0c654d56c5314c4c5650d514d5656d46255d2554a55d03a4cd2bc911cc570e81d0001a8c4d1446dc554c47542d5554d25c4ac1d25c1556355634d55d655c1855857636c074351562dd5056d55574c65636548c555454c4b74d1c45dd12d4c4da555a5c4553bcd32d4951e05a0f01e0001a5d5 else 0xc54d8c42dd5507496d4da54d54d44d55d4d4d656475845d76156d85dd517485585c154dd155762d7554ac54d0dc7156d0dd1d6465514c65744dd06dc65d156c63e4dc2f09b1f05c0f41f00020051515657516c646d34dd456314a46d85d1c4adc554d194c748c718c544d70655494646c71569145a5c750d57446d4b0655065456c1d50d45614634551424644d6d38cc529c8a1b8520d01a0001fd6e8551c45514c149456d514d856c568c51c6254d5497174251d455c454d6544d244c650c655a518d5169558d514c451585c716c145b644d7458d496514dd55251d37cc72a88e1c8570f01e0001fa8f0545074d6d462518d51563156344657655465b646b154d2d4c62c195156a44d641c5652dc1854c6355646460d5657156c554314dc7584554c64565255554d54d38cca2b08d1c8570e81e0001f7acd42c658d455625c525646dc4c1d254d16d456d41d6474548d52dc1d24554c6c4d644c71d05c695646b4dc5554d256b4d55d6c1354d5465c63514d5635ac165c63b8d12d4981ec5e0f41e0001f4bec18c654559454d3654654d51c6454947652dc47455ac616c6374654c4d4645c60dc6d49557646463148c65565906571549651d56c52574354945156d05646165390c82b08e1c4530e01a0001f1da41754c754647625d074c6b1d85d56545a5d46465515854c6c1c651556175452d496c4d55654a4754c6314585dd446b516d0d51da54c565d6419514ad44c4d4c53a4cb2b4911d0570e81a0001eef146c46530654c65c554c744c65545954dc563154914556c6545964754c1dd42548dd444697460c5611dd40d634d512551c4a5c52d550c1554ad614c1749656536380c52a08c1c0550e41e0001ec11c1854d56c64646d146d40d474c7655847554a5456244d6474756a448d57460544554551c76c744c605762d45051d7561196c6c4651655148d55d244c46d2d54d388c62a88d1c8550e41f0001e92f6474ac574c646d85c71846506d96d5c5dd2514c42d4d434c53156d36554654ac565485c555ad455445a4156d18d417615562c5445d46a44d4654510dd4c4256d394c72a48d1bc520dc1b0001e64a54456b552c646556556548d14d9474974d51695454c6d52dc1c6b71542dc5546d562504b717548c556c656555d5485dc63542571574175165685457554c6554d3bcd22d0961e05b0ec1e0001e35b8c644ac51d641d2c176514c5554569165d514c496c6561464771446d45a5c12d156d4c4b17654c454b4c5554c6516555454c57496d4c474a551d6d456c4976c539ccc2c0941dc5a0f4200001e074456557145514c7634605d544ad474651d856d3644646ad54c4c7474c6dc544dd554549456c646b744d244c6d16d4556d31ad454d25652d15854d554d714655463acce2cc951d4580e81d0001dd89d54d55856947452465d5454d531646d516d44d58c645c6476dc631c65c44a5c516c1548c5454c1b16d05d55646d1c63507431760c714d54c49148dd77057696c3a4cc2b4901c8590e81f0001daa016c654ac1dc6a57455465d246d25546517556d1562d5460d51a55d2d556556c625565c654956555d614743545554d4c1d44ad5d46536c18d5c6a5154374625d53c0d22d4971dc580f41e0001d7b04d856d54d7145c4ac7616d4d2465568d504da5c749543765565855d48474ad41d65754a5c70645dc691565754c654b7156c54765d1ac156d54c704c74c76a5553d0d62dc991f45d0f81e0001d4bc)) else (if g < 13 then (if g < 12 then 0x4d96463514548dd4c65ad469474d854c65c54d49750c45647554255548c714d714d4d48c6914d5ac45c1c68d554745254b54c56545251d2d45dc6b44c5c4d70639ccb2b4911cc570ec1e00022f8746b54d14555c6d446536512d54d6416d25450d5d1d2c15652c614dd12d54d61746246da55154c4d4c554c6d5185563715762d74a55556d51c6b455c14b1c6d0c3b0cf2c4951dc5c0f81d00022c9b458c5b4c646c646b0745514d94c545c645ac550d5148c54562c5754355646314c6558d57634c6555a54c55c654545495a54717742c64496444c65b44c5646c44380c32a08e1c8520d81a000229bb2d4d2c4d6154c65c134c45165d8c454d257465c4854d4568c7754306c55549548d568555d448d56c44c4d550c76c624546251d2d4b54d5a545d4c516d1c4c655390c72b0911d0560ec1d000226d7574c06d9654c6d25658c134d555d85c6c50d4d58d125c74c554ac5d4d6585dc525c465a46544476a5716d5c6c552c4c50d4d516d76051b4d47545765558c51c63bcd12cc961d85b0f01e000223e8ad46ad4dd0d44dd7156956d0754946556545d4c7174b7514c71da5c7652d1565d5d4c77516c65554d714db4d5564658dc1d54c617577436c4d45d4dc6b476965408e030ca420c6210421000220e6d55d25d74974c6c5658d5746c7658c4955a4556d976465b6d563451569654356c743656d0c63654c654c658dd551495d0d6468d7156da554c6551c4c6dc6c5953e8d82e4981e85c0f41f00021decd6d41d542d5c6dd855c6d45b45c5564555ad56c530485517754314c7554a51d0c5562dc74a565770774965c554551b574d25516dc06dad46d31765b4c1c76dd43e8d92e89d204611002200021af25154474d519174b5254d74c557424196d125456da545d1c65564747484637554ac454c65c6c4614456d65c51856dc74b136d45a471d425dd69451dc4d65616573b4d02d0961e45f0f81f00021805625755c7416d15a54585c536c5d42c6474b4d64765458dc525dd1561646d8dd4c6b4474c6318c56b12564714dd4d0d5125c65451d69657655740c44b5545774d3c4d22d8961dc590f41e0002151416d4d757175647445316c6d36d46d5654b445451345635162dd745695714565456c5654d56465516d07635476b6c4dd7650c7454519554dd1dd48c6556c1c6573dcd72d89c1f45f0f01f0002121d15d76971646a5d45b71745d65c65ac718dc4c760d754774b4ddd51576b4c456c1d5425c74b71d54d25645b6d5156246dc4d505c6dd25c1d5256d55971760dd42400e02f89d1f05c0f81f00020f1d55c74d350c062ddd51548c56d96d51c4596dc1ad4d658ddd4595a5c7174b4c658d46dc4d25d748c775168d6468c655ac616514d34c76954d5552d54d8d71576b3f0dd3009d1f85e1002200020c21076c65d5545d45d48d51c6d61654d4d4c5564465c7554d0c1756b5074354d557415a54ddc5540c4d8d6517456c6c465d25c45562c5ac65536c74db456a44d5c53c8d32d4981e05c0f4200002092f54c554b5d446554b476569145c46315456c634dd4d54374c076d51491768c76c48c18d555254c5556318c556475c568d574548d5c52c4d631dc645d45754c4d43b0ce2cc931d45a0f01e00020643c54b7141574d076d25c6d54c49714d256dd451d46b4c694dd04d2c696d56558545765354c55616d55745a5d5d4465d2dc565631d74554d6314d74a56d96417743e4da2f49d1fc600fc1f0002034a else 0x4d60c71656c51916548d63447585506d9185d555d050756ac74c47765514b1ac47765446555576316b454965c52c56556d540dd5076c55ad455644c55b06d4d53b8d22d8991e85b0f41d00025e49c554d34554d5474d0d4646c6d744ad5514555556d7148c6d4c75c6416c6c49550c46554659454d95654a476d0d5165c7148c4774d5c605c76c456955d6c1696d3bcd02c8941dc5c0f42000025b5a551445576954d254c7453764745757434c169755634d518d076c4c6554c6dc6917658c6d4514d4625154555659456d55a5d60d47156b4547435456c5694655613b8d22c4931d4590ec1c0002586c6556c7496545adc476c7456dc5634c145746d57455306165d5dc45c0636545d36c4b1455556a55d18474c74ac774d1c556b54954c747696dc062551dc65454d43d0d52d8981e45b0f01b00025578c1d4c754769456c65065b5474c76c7456545d48c6b6d43549716c714545c158dc560c4d55b45c655a5d655656d525525d44d65d1d6dc44247714c565b70646553d0d52d8981ec5d0f41f000252846dd244db4d548c4dc6dd611560d5464565760dc465946dc6475c4b647455c65156c54dd4512514dd8556c54d2d56540d55d565d553554d8c4760dd48d1d4650d3c8d32d8971e45b0f81d00024f92625c634d0754575d8d44855545a56ac1b4d647624546d55144646d916d0d4d471451c65c65c6b06d8dc463154b4c5b14d74507415646551476d6416d25c1d6473a4ca2bc911d0570ec2000024ca94d54b06d85d14d2c5d8514ddc1a51d548d4552c74344576d0d565447747615254d6515762d518c476b4519477651946525514d2dc1540c63646d45631446556239cca2b08e1c4530d41b000249c2d44544c4c7464715c6565534d076d743464645354d25c6c495568574c5054c45563156c4c77443154da555496d15454c5749646d54c6d16d6c4354d456c4355439ccc2b0911d8590f01c000246db576468c559654556c695d451c456c15685d54645574c134d51946d6525c4634d71854d4748d5176344ac4556d1d548d62547076d1565c5142d458447496d4d913a0ca2b4901cc550e01c000243f3c740d6d5451ad514d54b4655506d85d456c6d15456c4b5646dd4c6d744d4456525d6154d05d7156c1da545a445634d652c6d4d34c44d4c614c174dd4c534c5563b8d12cc951d4570e81e00024105d54565c6d74561525c62c57156856974c6c4494517437556c4654d45d651c4254554b717434c174d36c1634543146d45c5d2d4474d154b64652d04c5356d448439cc82a88d1c4530e01a00023e1e44dc5d84646d4dc46595548c646545c5a5c556475562452d55544947617156c5462d15ad47160dd5658c1ad5514d43755656dd51d2554d44c1ad4716d58c4dd73c0d32dc991f05e1002100023b2e14d74b451d0514c42d1d44c1addd4c65ac6517425c65c6552d5c47616d4d565c5525554a5c658c69655556564715631a5540c55446d4d655576d44c58d5651c63b4d32d0961d8590ec1f00023841d1543446d06d2544631774ac456d0556ac4965c06556a54ac7754554255714c585c6d36514ad5d6469754465454615a46b455d25d45555696545254c6591556a3a0ce2c0941d8570f01c0002355941b655745145a5d7156a55174974d4c4d5d945c57742458c65c60c55d48c4b544d8c614c46c7174906448ddc750c63164769654dc6255563145d4d51ac742d553accc2bc901d0580f41e0002326e) else (if g < 14 then 0x6154d65c56c1c62d4474ad4707416dc4b1846a57458c4db45565634644c7144769714c637156c654d50d4d558d514d246d54c531c7436d465552518c6c6c65c53a8cc2c0931dc590f01d00028d0fb565625135c454dc4c4761646d854c65475c65d1d4c6550c74b651576554c145b4685c6569585dd185145c6596564748465755563185474c6d1763158d4c57413accd2c4931d4560ec1e00028a244456c744c704d6454549465c497451646dc1659525c16306d54d61706b0562c57156d4c7130644d656d12d7706c45565497145551769644d2d48dc4d55d43565398cb2c4951e05b0f01f0002873e44d4425d4ac1d65d49564157652545d549143745768d536d51c605c5636c558c4d7637456c60c56d06446556548d551ad544576d846365655544d565c54955c63b0cf2c8931dc570f41e000284520dd07446d596550c65da5c65a4716d24565545a54c6c1d5562d506d5454d456c7585c1856dd2d14d85c4d4c514d544dd15a54d561704d74a55c44dac60d555c73b8d22cc951e0590f01f000281644b6d1565c616d455c65647696d4585c45762d1974d0749565d2dc54956c4d654c6551455474c754c6b45c1c760dd1b457742d125c71ac6550d74c714d544d4613c8d32d4961dc5a0ec1c00027e72655631a465d657624706d4465556c4d70646a45641da54a55546574549645448d54765554b1d8c48576560c71c625454c1d56525c45437148d646c55c6c54749394c62a08e1d0560e81e00027b8d4d48d74b654c1455651c4b148d4474518554d74c614c550dd1d646d631d42dd740c455c4d1d54dc1d64563185655c6d1474b06dc435c650c6d8c51d75654d5463a8cd2cc971d45a0f020000278a347548d468dd160c5d144c5654d505d51d164615dc4d44d4d516d25c574553744a5d514c145855d46254c0637654544c6c536555645656365c12d4d0c54d58d5c398ca2b8901c8560f01d000275bd65d625d5454c6358c45d44555d56545515658c76152d4c75658c1b4c6d565964776c6b4d5706d4d44dad65d05c6549454c6544d71745d71474d451431c4ad5c53ccd52dc991ec590ec1d000272cad4c74965d5546a55658d5b655585558c0656b5154d0c46515b4d575051c6d457554545554d944dd546d4d454c1970745636c134565c6d15a5c6d4d5b6448c7693c4d12c8981e05a0f82000026fd9654c62d1c748c5a5c65c658d55516d5946516dac55d4c55445742d556549454c71a5dd458d5544d4c6c61714d1d4c4d1da5565c06d9651ac5654d55d4b45c1253c0d32cc951e45a0f41e00026ce956c6c5dc6d2d510d5c16596d69554d574d4ac5c4c1254dc5615456519646d454c5d485556d5a5d474768546b55d42dc54d65450c4d74d45125634c63575543543c4d12c0941e4580e41d000269f850765457552d45760d5a5d42d54c1ac524774d0c61654c756314954c69548dd1534d174d414d431c76474c7546d04dd4c556d4558465655d0dd48d454760d7433b0cd2c0931dc5b0f01d0002670c65c6c546514d545d59641685556247558dc1556536c5c4ac691695d4565c55c644c454c55617576255965c4745854d418d4a5c6d857456518565560d15658c4b3a4cb2bc911c8560e81c000264234dd04d51d5c60c54c594d656c4614c6dd254d5454355616565d256c7068c6dc1556c4c75ac656d50617546d4a554d1c4d71d4544531742554454c7554a5c75553b0d02c8951dc580ec1e00026137 else 0x5d25694d4d34c74d25c6565451374d44c56561756d2d45d4170646d4574d56d4568d650d56dc49065746c56b55c4ac685d652d5d5149554c654c5d46559514d43c8d22d8961e05b0f01d0002bb9874d645d34c4645c625d4c6c74c6556c54b74c65514541714a556c554c15685d4c6165654d544c7718556d0c556554d6345454c654d94d646465546d554d444573a8cc2b4921d4570e41d0002b8ae52514d464554d51563546585d7685116d54d46454d550c54c6514975542d45654c694d514646475c6d4455a465c6554551b174c5156256c55b45554246c6554d390c92b0901cc570e81d0002b5ca4d2514c644c6c546596565254b6d460c4dd847074dd06b04d5c62555436d5514641c6d5625c46d1a55485715434d6d85c1856d554d504ac75476974444d44761390ca2b4911cc560e41c0002b2e656144dd555c6254ac557454d1d8d5154d4c5855635641451d743544654c655174ac744dd15c48d54c4d645254d304c75496d555d542d512465ac75244576254d3a0cb2b4921d0570ec1e0002affe34446d0c774b14ad5c6d49454c5c49474db447685514d314d714d16dc18d5469474c74d50d18c76c6554585516c1ad474365c5254c554d518dc7554b6554c5623acce2c4951d8580ec1f0002ad13512c758dd565c6c48d46c6546965458dd6554534d74c4d6165d65125074525d474c185c74b646d8c176565d1d054c74b75174c64494c4d62c55641dd8d6855643b8cf2c8931dc590e81e0002aa255d54c1db4548c5257749745749455d254c48dd554d34c7454344465746565d0c6564564747436dc554255c6b158545a5152d14476d54d0d1c742dc4c6352c5553acce2b8901d4560e81e0002a73a6b4555d50d634c4c6b076d0557542555c454c55ad46dc4c654c6459525456a555d465646554d1497556b4d554595434c65345c6c16d554c546b065a46d456c493b0ce2c0921d8580e81c0002a44e754451ac55c4c75549456d254d54c74d15c64196c7425555c655456548d4554636c556554c5641d0c56a45146b4d54c55d2c6d5c685145b6c7416540ddc4611c39cc92ac8f1cc570e81b0002a1674ad444556d4255d4c454c4a5750c15696c74476c4c4c5d255146b5c451c4dc644da45c625d4d4d534514d74c46251947435549454d7177495d8c14556d61445d398ca2bc911d4560ec1d00029e81254c458c754756c556a44c644d2d546055465565c6574d4d654a4558c154d641ac4c57456576a4634d48c7048c54d2d10c45c56b585c474165d154d6518c6dc138cc62b08c1c8530e41e00029b9e556d774c46516556c7624534c12565d56b6c4d6dc1845314474c4615c60d5c55d4d4d1d3646254465b654d056d2d71454c6a554565304b4646475446d94c4d603a0c82ac8e1c8550d81b000298b651d451da454454c5a5d54c65246a54d585514da549060d7545634d514da54b65140c45d365c1d6475656d41d0c5625c7156dd455434647744dd445636d454c6d3a4ce2c0951dc5b0f41f000295cdc4344745691dd76054565197157485d6d71845ad4d460d454761576d17576146310d5555a5654c625765a4748d54452c68d545d74244b5254748d1a5c55425543a4cc2b8911c4550e01b000292e4d7690749706c65c53154548d7616556251d42d4585c06dc714c55245d4c65555560d154b755563154316976c465057691654d5416d1554a5dc4659654d554b6c3accc2c0931dc590f02000028ff9)))) else (if g < 23 then (if g < 19 then (if g < 17 then (if g < 16 then 0x6d6c474d944c63064714b6d5658dd506452d55d2d554c5dc6d4345c5c6d504d555454d55b45506555760d44db74c06d555616556d5654d465d2d4768575d45c53d8d92e89a1f05f100210002eaf35657546dc77476475554c6d54dc525d76d94c6596dd71574a5555568d44ac7546917646b654d2556c56dad46c74d2dc1654d6351c56d43655d2d55d16dc75d4741ce430ca120c6410c240002e7ec6b56518d65d45746c4c716c5c4c7076d5554456d2d56d5554dc6c55da46c6474616c6585d7465d616c658dc56351654d548c558d55476dad116555574314c5153dcd72e0981e45a0ec1b0002e4f54760d71745ac654974d1654d54d46345c7165d2dd46b464576d6555b64745b4c6d5495c76945d714d4d6176c6506551455c685d5d6d454651646d5134569154d3dcd92ec9b1e4590f01c0002e1fed2416c6b4551c74b6c4d6b5165d647651da55185d71743063716c54c77076965d194d4774d491b4d46d4d5c4d5651762d554645dc563454c6568c5752dc154543d8d82dc9a1e85a0ec1d0002df08d544914c65c54314dd85d1c655c62c56d506245756c550d5156314d714c4585454c654c5d8d545625dd55743552d5744c565d4b4c12dd71455554b7465c651853b0d22c8951ec5e0f41e0002dc1c756555434d4dd655c4dc456b454c694d6152c745b4c155654d6469654d2d4c74d91761646dad41dd43465c6d46b14d55174d2dc65125434d5554c4c71d2d45563d0d32d4981e8590ec1e0002d9288c7743744d45a5c74c652c60d4c77465add44641854d49657754c45565c46b6d456dd8d5d55855652548dc69574965d6596464654c6554d14d476c490768d74c3d0d42dc9b1e8590e81e0002d634616d6d0d51d254c6555b14c6dc651d2551a5056dc4d645d4574c63774d6565356d4c4745d25625d546dd5705634dd18c4b1565a577656d16d54d5494558c6d553e8dc2f4a01f85f1001f0002d33ac56d1da54dd4c5c5637154db4c656d14c56c4dd6c56c56d54d5436c56c749714c4d6c7152d4d61574b5574b5157485c74768574d449556d5c6444db1c76d06d53f8dd2f89c1f85e0f81f0002d03c176a55c655914d6556c4574644d52c6dc762551945c45add16546517176574a5d751658dc762d51c49654c6d1756c6565565358dd5558574952c4d634d71c6c53e4da2f09d1fc5e0fc1f0002cd435b168554d76d95644c634d45658d744965555446574d8c6d856d4dd54dd1256c6c4c5d562dc4916c74c5a55558d5754b4d41b706c55c60dc654d254c652d51c43d0d42dc981e05a0e41c0002ca4f5d554b545d2d45056da55554ad474549554d6152555476d555a5048d5743574d17765565156114d7646b5465ad4145c5558d556c6375565436c54d31ad6555313d4d72e0991ec5c0fc1f0002c75ac760c54774c6514b65506d1d554914d7056147654c52512d55c657654356254574d74460d46d4174d65484653516c4d7458c64695743574507625c6d2d5584573a8cc2b8941d8590ec1e0002c4704d855c436dd12554c74914d6d51c4b1565b125d514c655d476c14345d52545d8d51763196d15655545d365514d654d0dd7154d5465546b5065a551c4d555762d3c8d52dc991f05c0f8200002c17ed514d34d65b4c54754d4c1d8c744d74a45d456554656d54d6354c7158d4d7496d56345458d55545555d4d1c42dd5540c6d46510d76c6c4d44d96516551c6d4c73d0d42d8971e05a0f41f0002be8a else 0x16c5254dc6c6254d464635651565456c4946b5464145696c6596d565494d5558d46c6318c554c45696c48d4747696465a56d0c5525c52c4ac54c4d965714254d398c92b4921cc570e41d00031979a554536c45ad47155455462d4c4d6c60514537476176c74742555760c5149744855691658d574d562d40c7156b1d4646370654d74345c5d68554a46d8556d54c3a8cc2c4911dc580f01d0003168f4568c71565456d48c75c634d51d4556d545746855561646565554d958c646d4554515446d45631c6c4c46596d5635155658c6174650d656d25c4c5c74b0637653b0d02bc931d45a0f01e000313a3c651d625d55476c148574644c6d74dc544c646d554d545246c611685774b4d514654c6b07655712c4425c55b6556c4ac4d8c5556574d4c1307625c4d2c6514d73accc2b8931d4580ec1d000310b8436c57148d6244d546c6556c15458c4c6d6310c54d4495d455c48c6549716d05c6d2571446548d51d2dc4c4b646c634dc1dd455061562d5714545d615745d655398ca2bc931dc5b0f01e00030dd2545c0655ac4ac6c5654565ac765255c1ad614c7494d46d25c46b6d45dd464552d1561706a5d454ad074c6b16465c5d85d5652d45416518444d6c630745ad65563accf2c4931d0560e41f00030ae7555c5651d057454d654d654956456d452d54d4c71d625d65a545845d85555656471c4d8d614d46251dc4ac156555c654552d518d518c654d436c6b4c745431ad3b4cf2c4911d0580ec1e000307fa515631856507658c5114d456c54c4916db44474946c4c5a44d24596dc0656c6115605c5760c655d44ac6c546464565d5655345510d6d4d2551ad4714d36c1625380c52ac8f1cc570e81d0003051a55546306c646d94d474d41ad456965c6d52548c76506d5c45454a55156c64546c1ac75565d41c6c4ac4dd74c659464768d4b644d6dc42464654d6241c6c6c6443a0cb2b4901d4570dc1b00030232c706d455545154a5c154c744d60c1d54c54d574b4c48c560c716c4dc4655c7542d557549156b4c6dc4c14db10dd4474a575461560c74845659651745ac64653639ccb2c0941d4550e41e0002ff4bc760c555635445254577145146d8c76d4304ddc6d10d554634d54955494454d46174d545156a475304d64746d4d515655758c154d6554354d456a55754c545633a4cd2b8921dc590f01f0002fc6251d4c7161462476d4c454da5546576414b574647074dd4c62448d455d1646dda46dc144565b455616c6d85c4dd8c46476c484554d518d56c654c63145715651439cca2b88f1c8560dc1b0002f97ba5c546d54d74dc6d846576418dc7474da5552555576a44c4c752570748d5194d55254d54955485c1d65d6448d5746051d74c44c5516d456d118446c4d740c5ad3b0ca2b08f1c4560e41a0002f68f47060dd4d3064715630646d16d5565552d07434c5556a5d5494658c1c60dd55c4dd5d448c748552545251dc60d54d5314d448446564554c64514748dd1254756384c62a08a1b8510d41c0002f3ae3545176d0c62556c18d065ad5446518d5144476b15c485495746d5145446d1c45744d5d5846568d44c62512d518d474c4246c710c4d456506b714306dc4d1d25374c02948b1bc510d81e0002f0d15c69645565c4652c6d54434d174c63546d4651a47514d4d4697554b714c564654b76464742d1ad5056d44706c71c636456d454559451d548c71c650dd146350c3a0cb2b8911c8550e01c0002ede9) else (if g < 18 then 0x54d34d644d46536c4454d715494c491c6ad56d4531574d314d6a474515d6c718554c45691d65a544758d744651d46546d4c75d54d1749704c6d4d58d45574d253bcd12dc971e45d0fc200003483f51548c5345774376510d46c56dd0516c4dc7556307658d4546dc52d5496c44554568d7446365d515740d6dc6d56345d1545185c4c5634748c7585574c714d3143b0ce2c8931d8580e01e00034553c7436543744d744706547760558d1548d707434c4569477455764565430654c76c5484574b06255476c54c6d45d6d5354504c7158dd514c6544706c46357434c398c72b48f1c8580d81b0003426d5d8c6585d70742c6556b44c65d544906517655a5d5548d5d1451c6556d44645b6c14c544b7156155634d55c7565185c515d40d564714c46855d14d62dd456d253b0ce2c8911d4590e82000033f8141656554d5c65dc461554d054d458c6d5456c451b56506d76d85545906d76456575244d5d4c6c1c48c554576d534c5254d8d55d5485c4d49456c6b06465d65c03accd2c4931d4580e81c00033c9665b55545d5365568c1da465562d5474857624558c756c1dd2565a5c15574b5168d54d4658c65555645546b540d5c4d16d558d514474c554d565651d1156548d43bccf2c8921d0560e81c000339a763764544c7164534774c63656b1c614c768d4345d565ac685c15452d76551d8d41696d19474d0dd4dc6545545716da545306c76c4d16550d5546a565dac5568d3c8d62dc981e45c0f420000336b5544d5557495154d7076c4d8d5714244d4655474ad54965d554545d65655495d4555c65450515a5c65b074d8dc52557694d55452d4d857546c704d647459654c73c0d12d4961e05c0f01e000333c56d0c19656c4d8dd14c6dc4d4d5c585d544d65c6c4da5541707625554c5d0d54d6b544d24754a5744dda54db0494dc62575c6c65c4855456d55d05d574306358d3c8d42d0961e45c0f41e000330d357704d2d77485536d546464715496c4dd8546b04d5471756ad518d51c74c6174654dad457454558c655065a5d50d474da5c6c1ddc654b4614d54574d354c4d0d3c8d22d4971e45b0f41e00032de145658d454d51b645745595d5434c5556c54d634dd646a54b7565495765545c55d4465c656d154c6d5155458dd54650496c6d434c65d654d685496d55556b04d53d0d72e0981e0590f81e00032aed55a5c5d4c56555c425d454c5dd2569516c434dc44d355749746d5456516d255655646974c5156b4c646524574b5436c714dd4d856d548d41ac56dd8d56d5654d3d8d72e49b1f05e10023000327f70d62c4c457544b4645706d474d8548475d246d5545ad52574d64758c0745d1c685c545743554c714d704c6c14d55646355254dc50c764631765707485654d71d3a4ce2c8921d4590f0200003250e568c4914d516d05c154b6477494c6165176510d706554c63554d56d54655454a4768574c476c6b4c4c15694d65465546176c4d15656ac14506d46546d174c546398cb2b8921d0550e41c00032228b1565512d56c576c625571adc1761524655625512d5543754644457646c44d245dd62465062d45d4152c4d74374d41c6458d555251c4c1c634d4744525c5548d394c52a08a1c4540dc1c00031f4351c6d1462d5d54c46545c6c644d465ac564714c7431425d4554c71c4c7461546d544c1d548c46d45437474c655d458545746c4c1a55165846d4946456d457563390c72a88f1cc570e81f00031c5f else 0x454516c1d5652c6dc5d8c644c5491446d1c74d471455d646450516d34dc7474d256c45c554a456d51d24644d6549644d60d56d474d5506d064654d256165c745398c92bc901c8550e81d0003770e6318c6c4ac4d0c6b5646d71c43148d65465631c4d754512474c6a54d0dd1246555c4256dd15625c6574d2555634c658d515451db4562546b6d51456c495a54573a4cd2c0951e05a0ec1e00037425691655476554c54d525545d4d46da54474c45116d4c0754a51ac751769710d6d4a46a5552dc544c1dd856dd455c48d16d458c54ac1246c6556c156556d136c163a8cc2bc941d0590e41e0003713bc658554da5c065c4356d156304d65749574d0651d655554c4b4c654b754625551765695565d18555455d6314d446d585065c6d652d496c56370656452d4d05d53b4d12cc951dc580ec1d00036e4e44c6554646d65d6051a4654dd4c659651562c707760d4718d765244c6c4d65955562c497076255d46b45562dc50d45654d6155d7614c6c49445d6b4574d6454d3b4d12cc971e05b0f41f00036b6144d476944b4c65c1631d25c5a55d1565d45d5549574444c5d65506d4551c6da555956464658d51c6254c65d51574d4558d544c6255d169165744576525d4d36d3bcd32d0971e05b0f4210003687265450c55d56c75148c4c4c6dc6560d5161556d542d54b44d25514b5251764562c4c715654d16c554c7164654c134d65136c14d456d4a474c7546d13651d4241438cc62a88c1c4540e01b0003658fdd45a57644c18ddc496415768c614d552c644d254c6475d48dc4db4c47435556055465c60d763546c55646c531462d5569651c458c76c50d4c485c456d056c6439cc72ac8f1c0540dc1a000362a8456d8d54d65145d562c615a55748c74c6554d54435c6dd4148c1a5c743754d2dc4d5654ac571434c456c65437557454595a5c563714a474c691c6954d6b4d5c53c4d22d4971e45c0f82000035fb70d4d54d1254565d056d44c4585d74c56256946554916ad46d95574c4c7754c655314c6a44d544b6545b14556d1254756d14c4454d4554d68d414d5c4512d65763a0cd2bc931c8560e41e00035ccf0dc554c70655356c4c74db4c646c6a45554c5455518d554ad7496dc704ac458d51560d5155636d4148d56dd4c7148dc55655474d75156554c46b75565545c7623c0d32d4991e85e0fc20000359df54c6d1d8d5656dd946554768d159474d41d57425c75d54d525485d4c6314d50c654576c6d55c6d57462545545554954d6d8565562dc1a56c696d55434d6345603d0d22d0941e8570f01d000356ebd5d5564655d50d464494616dc1ac554d118d4754d56b4d560c4b15654d565651d316855165c4c5d96c4c65c641dd4914d745d554c56c61655548d65185d742d13b8ce2c8931dc590f41d000353fd9714d76565494556dc4b14d5c7056154d704855557496d4d2c4d6b554555765515650d5645565d8c6476554456c156c5a54d45536c6546536d654d91d6560c753ccd42dc981e05b0f8200003510a465c65c56b06255654c7154dd06d4d5b4454d4d4c544d36c474d352d5c165b644574d654c552d654d15ac544d6d40c696c650754b74d655d54c06174630755623b8d12c4951d8580ec1a00034e1c57704c565655d3062c65574c6314565446d16d2dd156d55a45d447152556c6c6456d4525c71ac1458c74ad5565060c745b14c5576d0d516d65445b4c474dc6d43b8d02d0931d85a0f81e00034b2e)) else (if g < 21 then (if g < 20 then 0x65d46d0d554655185d65d6458dd06165c44dd54dd1245b1646d07748d534d454c54565d4856b6555a54c650d634c555549554c65a555c650574b4d156d4d25c63bcd22cc951e0590f0200003a5c8536554c74585146a5dc1691576545555d576c1634c6c4c4354c716c4ddc5474c6b516d6555c6356545654c4645557548c56d5d4655065765435d4c5556c54d553ccd72e09a1ec5a0fc1f0003a2d50754c196d5856d8c6d54d4c56d454c65846db641c6c6c5568d512c74558d57454d34d585c714c650d54dc4dd4365554b1554d5b4d462d514c6d444d6474471c63bcd22cc951dc5b0e81d00039fe6a56c74d1351656d416c74c60c7424755ac4b4dd4576a47142c75658c194d65d548d58554576454c55d542dc1ac62d5715654c5556534c706a54454d7455d8c653bcd02d0951d85a0ec1e00039cf71d25c5d485545744d712c7695d4d4d464755496c696d4c650d506d34c1d485c4c6c54749654c75456d6c5555491457771562c1b54765495434c6a5c52d4c56d73c4d52d0951ec5d0f02000039a0614914d8d5d644d2c6d74c505c555658554c716444d57434651ac65455d0d6474d544d0c50d55535563076b64558d6a550641c763465685d546056da545554d4939ccb2b4911d0570e01c0003971f4555458c5b4c644c4b546254c71545c5c745846dc1a5c5a51dd48c625d46d135c4d4c4c58c6476556a55654a4707658555c658d5d6c58c458d554c425460c751398cb2bc911cc560e41a00039439ac1569712556c47745b6d451d74584654d634c1454d745654d34d074b744d76c65a4505d5149654a45468d4565b45c5d8c768c656971c6548d418555560dc5253b0cd2bc921c8570e41b0003914d4c4914c756d7654c6355434c4d8c64495549454ac5c4c545658dd55b0748558555c56d2d068c75460d45256d55a56c655765c4554455758c65d611425dc50c4d3a0ca2bc941d8580e81c00038e6554dd4d652c525d55574246465134c754c45c1569710d6d4b174c63185d55634c4548d54b1d8d51d458c7644760c6254951c6c5754b4c4850658c71d548c6565639cc72b08e1c4540e41e00038b7e51c6314655d1c64564655525c6512557574c651d854945156b712d40c6c4c754c1c425d6c4d645c6a4562c5651565447417156d6555691a5c65a474c636c4da439ccb2b8921d4580f01e0003889746dc45b557456c6b54605c4c4974d6c562d1490655a54d5c55c62d4d0d4c6dc53454db65690749654d0d55d16dd644d655468d55458556574644d55615d5494d3c4d02d0981e45b0ec1d000385a655d4d546b1246474c16d565d44c631c625554dd4d8516d416d25c191c6417748d71d614d506515d65765450c4d44d56155d4c656c544d552d51562576534c7623b0cf2c4941e0590f41f000382ba5564196d06c476c45516544625652dc54c76c75525c1ad4646c46549556c6b44650d655ad5636d4645d458512dd4c158c4576b45459651ac655a5156d54455da3accf2cc941e0580f41f00037fcf41c68d5655574b646d58d464658c5dc425c16585575546d04b65615743716c652545c654636d57062563554b654851596548dc496554576525145774d5634c653b0ce2c0941d4580f01e00037ce349143565685c195454d07563774c65251b4dd51657658c4ac1d0c547496519564756b65c454c4971d4c625d555605744dc654dd146548d7554d4d5ac165d51d53bcd52d8971ec5d10020000379f4 else 0x5d51dc4d704d6d18d45554965c5a556556344c75716d548c7556a41c6c6374dd14d456d11c645656375476d256945d46dd065615b4dd5158d4d48574975654d3d8d82e89c1f05f0fc1f0003d4b1c76c4c65c654d55568c50dd56d47074b754c60c55944d565756c748d48c4c15d7496558dc5ad55634c56c5d4d65d459744c4d4ac55c74d25c769545946c4c7143d8d62dc9a1f05b0e81d0003d1bbc5d56a5751456548c715616dd1845dc60d4474b74d4546dd45a4544b56468dd42554596476d5454dd946555455714d2d46d85d4c6b5452454656d54b6465318d3c0d22cc941e05a0ec1e0003cecbc4d544d715568dd4c64615a54d46545765d435c754d6d1245615565774556b5644d6d1d355644dd54c14c7695345d70657436c45c6dc771685452dc75546d1a53e0d92f09d1f05c0fc1e0003cbd34c65574c6b1a54c4d3176165c5c6d4455646d5c655550c56c75416554ad55d424714d45d61546d4d54c5456144d6534625dd156150c076c457718d474c456d513acce2bc911cc550e81f0003c8e88c4d6971c65d45525476c14c6597556c4c6315494d616d6d4c06d4475d54a4574351446dd36460dc6468d754c16c74c5d45135654dd45464646d8dc55456d7043b4cf2c0921d4590ec1e0003c5fb9715616dd55b154554a5694d55545b4574d06b45565715456c6d4554d596d5694514c65c6d0dd55c4b474b454b7447436d44685d65574946c7655945557653163dcd72e49b1e85c0f8200003c3045d4c6346c71745b574c4616d458dc5654db04d0dc654c65707496556d1c64646556c6d85c6516d16c52d45a5c74a4759456c74a56b14c56c611765365049476c3c0d02c8941e0590e81c0003c01465c4c1c6d4c474c7446574d54548d552c749756546d4556535254dc54d55c6d456356549465255d56545556b1944d6471745ad454d456525c525156d4dd546a43c0d22d8961dc590ec1e0003bd244c454d56475c65d6512551c761525545d7165945c7056b14dc4b56d545454354d25c5306d74c652575465146d9465c4d55d4c514c4d4c516c474c74b654c65d53b8cf2d0961e05a0f0200003ba36244c4dac654c5d465194d742456d5555694c44d4c54d658c647474c5556154c65d6944c76d2c4c1d8d55c74c456965c463148d555a5c474965154dc7196c156d3b0d02c8961e45a0f01f0003b74a54518dd5454535574c65565547743554d50c774554d644c1c76316d5556350657742475574c46157076ad4650c654d25c71c56c75d0d14c462d5d4c4631569153b8d02c8951d8570ec1d0003b45c74d525c154d7131556a51743594548c7654d4d41d60555556316d34c6c4d41c65c6254c6550c765651d344c647637714465c5b646544db16c4545154d6d185553a8cc2bc921d4580e81c0003b172d14c4d4b6447434c4d9656c544d6448c4956d56055744d655654c6c5564707562d6d555b04c4256dc1d652d525551da44d4561516474d6577468c54971460d4d3a8ce2c8941d8580e81c0003ae88658c5556c1ac4d4d25485c4d5685d753056245d5691455465965c554d4559514d45d5744b5c605d4659654c7514251d4c4c55617456554575dd560575144c7563accd2bc951e0590f41f0003ab9d854b4c4846d7514c4762d5c1556c14add1345c456b6548c4d547494d4d144ad5656317644d54496c44d51b0756c6c5a4646d8550754da5c56585c143134d654c398cb2b4911cc560e41b0003a8b7) else (if g < 22 then 0x154d6d851d2d47552514c4d4d5c5459645ad458c53446d8c654524655554c4c42d4d244d254b4c4965c06d1d45645644495656c5245dc4ad4646d540d71dd446388c329c8b1c4560ec1d000403fa37451574d455162456d4c6456171ac624646575915654d0555560dd076c4c52d57148c56ac634d55c4545c4da545d4c465d5148d5763068d41c625565451a5c1394c92b0901c8540e01a00040115d4dd4463656256556917494d512554658456574c497154c5534dc18555d625742dc751460d46d45744dd5c6585d54d354568dd15a5c6d5458c4a5dd1c656c5553c4d22d89a1f05e0f81f0003fe2465c5c563056adc45415574d7651165056ad45d8c6d48d74d518465b5556b4d64574b4d4d56c1a5d516565d2d4dd645dc65d5da474c6556d575c5616dc754d1a53f8e0310a32146410c210003fb261d56565d476556d6546d8dd46d9457654146d65545855d54c1a5c65517556556a5d15b654d2d4d45b64156514d536c762d4d54562557646d85696c6dc746db4d3f8dc2ec9f20060104220003f828d51769647515636c651b45563546c4d543554c6c1da56c76d51565c6d46d1d54a5d156d18d556dd4314965c744c165c63706d55c496d56474625646d55d45d443dcd72e49a1e8590f41d0003f531d5c6576555485744d50d4dd1d94c563716c6d46d4351564655d0d74551d4554b454c65c1d694434d51b474c455165b46c5476b51addc546474c6d5955565a54b3d8d72d8991e85e104210003f23b4d5d4765634c71ac157637646d2dc5d0c654c5476b4d51d50c6561656ad5446b07654d655a5c650c4748d49765c64647556b65544554d16c6d45656d0d4c658c3d0d42d0941dc5a0f01e0003ef4716c571ad51c6b544d7456c4955d4a556d164616dc18c574d2ddc16d16c6d8556c5056dd4c50c65dc4451c74ad74c65b71446d9062ddc14d16dd4d6474749474d3d8d82e09a1e85c0f0210003ec5124496dd5456a55465d548dc194c4c5556b10c5448dd646d45714d16c6118d714d4540c435774d0d6475446d5494c4761714c764714c651d25491ad554b455543394c82ac8f1cc560e81d0003e96c5774b517616d4d46d4b455656d2d544b4c4d45d4d514c4dc57436d4657554d44496d752417655465c6d4950dc55d611761746255616c6585c706576365d485d13d4d42d0971e05a0ec1f0003e677dd8c47494647554c6c48c5576365c1da55659717436c4d696454756b4c6a5c4c4d36c5c4dd1646d18d46534c4a55556c6596556c76c4d50d5744636dd15d61653dcd92e89a1f05d100200003e3806d5542d4d71562c4c74165c46b7154a47762554743125c46176516d451c6556d1b6414574965c556d45d6d15d647176345748555c655456c4b56d14d4dc659463c8d42dc9a1ec5e0f01f0003e08e555549574d244c6d4b654d154768465747495556556c1dd42d065565c5346554c5257714c4dd06b15455076c6b4c4651575634d65c6535ad4d55474d8d6d25c63ccd52dc981f05e108200003dd9b456b176d455452dd45c657476b45554d4d65255145c5574b454d6dc634d4d546a5d6515a5c4c4d34dd45d4d6512dc1c657651c4b4dd06d45ad5d16254d596c6d3ecdb2ec9d1f860100210003daa03506254dd565c5b4c065c5dd2dc645d556a516c57744c558c714d4dd51c654d4456d91d60dd45b44d6d455ad5d456c4595a56974555574d5659641c6c5565ac53e4db2ec9d1f8600fc1e0003d7a7 else 0x6c74c65565c44d2c655634554a571ac6536c6d2d4a47154d6462c571c7563645a55653656d46450d596d4d542c740dd5c4d4d555424562c555c749714ac6d4573c8d42d8971e45b0f0200004326819474d54c555636c4761474d515c4d45656b44d1d60dc65c55c6450d474ad550d45443545765536d5156054d5b4516a4631d65c65c1485d704d554d15c6344623a4cb2b88f1cc540e41a00042f7f55d16c62d64605c445d549165c65196d4d44b74d074c71494565065771ad515568c712c704c55560d54657455d25456571548c46546d437645d5631437148c6539ccb2b4901c8580e41c00042c982d55916dc74ac515495454b717454952dc715455c768d54d8516c514dda46554596517636c45c6d446d1b455d64449646c62d5574745555856c4554d4ac16dac3c0d12d4941e0590f41e000429a874c58c4d056856c154554c6345504dd5655154c525d50d706b16c7614654c1d4c550c54d54c74c5652d56c49714d74c5d346a542d54c691d6548d54d54c546d73a4ce2c8961e45c0f41f000426bf4c43156561656d254c696d5146d4d561465dc143744d65456318c58dc7160c60d1c45d05c16dc6456456b4d646c71685760d44c55d85c1c654c5255d15616c62394c92ac8e1d0570e41c000423dadc6506506b156255494d5191568d45c49448d548c74d46515425d1d4912dc154971485c5474a45558d4ac455625145916d05540d645654c16b18471565d4518d368be28c881b4510dc1d000421005c0656d7555425d16d1448d514d45554d16d4b45c695490644dd4d4b554743148d5554d4d546a5d50c14536c1756a54d7546510c6d4c15485d48c55d2414d57539cc92b8911d0540e01e00041e1954c625d06585514d5747576b712c46244c74d657558d5651251d6114c4dc474d54b6510c4756318c650c4b4c558c46254dc4965495c48d4176416d154d25d15438cc82a4891b4520e01d00041b369704c56b4625d714536c165145355740c5455651b704c547635da5455646b585c1dd436556574658471748c1b654c7544656d459145447169514447656504b52394c82b4901c4520d41a00041851d5514947636516c454574d44c56506471d256d548d458c695655c655145556d5474545694dc743651760c6c647065d25dd4856d19065554ac5546c65854c654a3a0cb2bc921cc550e41c0004156947565495c4d7168d154c4d4d5d25d7143754c156d44ac764631743554dd1d48c75460d47446569718d54952d45d44658d525444dad12556c4b536d5546448d443accc2b8901c8550e41c0004127ec6551765654d3564465765455446571a556a45c651b45d65c6ad47417156d4c744615563554d0c56554654c7514255555768c1244d74d51c74d4635d2dc469153b8cf2c8931cc580f01f00040f90659755743516c6c4d65b456d0d46d45655d05c558d54d4c1c760d605c6c53716c4c14d56c7158d4c076c558d574651d05c5685c1554d16c74462565555658c653b8cf2bc921d0570e81c00040ca2a5c64710c474c77644c145ac774241ac71d485c52c4d6525555548554dad5554d18504d74574856dc5116da5c194c7448575650d71a5d196d12d6541656c15c439cc92bc921d0570ec1c000409bbc56d424546da54475565454956558c4544625564596514c48c4dd5436c145906adc4d5c641da5d06504d56c6470641d2d46d8c6255194d61149455c574d5484737cc22988d1c8530e41c000406dc))) else (if g < 27 then (if g < 25 then (if g < 24 then 0x4da51c696d515856d56554471d2d44c555614d5114c56b556d45652d1d564755634d076c6d0c4596504c75554dd445d560d4d64771c654d655558dd154c746513c4d32d4981e05b0f41e0004612974d546d514551da555965d4d0d65515745c4855d4569552c656465c545c6d3654d344c658d56c5c6c74c71d65d065316556514a5559065c717651565ad60d5553ccd42d0981e45b0f01f00045e36c5695254d714d54dc4c4542dc1ac45d7696551694d74d31456c546c1c776d10c7546576c5714d48554a57525554d4b4c718dd1d44d2c16d5750d646d846b54c13c4d22d4971e45a0f01d00045b4545c5536d55a453646576d447074d8c4d8d54c65717491654d55dc4c451585176d4d06b750568551b646c6d4c6156465c47615a456d4c4754c5525c5549545da53b8d02c4941d8580ec1e00045857554c15ad5615658d45d76947494d45155768c74d6574d74634d515456d560d51c74d514765447746465c6d37456c6556d1d30565485657714c64496555dad54d3dcd92ec991f05d0f41f000455600d45d4d63556565463546d8d51c6c64631c657174d65456b4565c645646d34c631565562dc62514d51474365d715636d47458dd1d4916d47474c6b4dd12d55453d0d62e0981ec5e0f81f0004526cdb14c7145b57458c4b7454c707636c0756d247576556d4636c4635454d564754d34d62554b6c476537646d254d54d135576850646d58dd452dc65646555d4c453d8d72e4981ec5b0f01e00044f76b7064655976d456c46d565971646510d55658d571654545d25d54315437557454d41d365760c71ac6d954545854d534c65d485452dc6dc4b1455554d8dd5c4d63ccd32d8971e45b0f81f00044c8346516525d5d1251c614c6d85518c55d4c1c637457458d714c4c4d625555685518d54d5a56d8c451d0c56596c156857454d646d31add42c658563445dc60c156c39ccb2bc911d4560e81b0004499c55568d5561645b4d55c65745c74ac53146555451ac641763154d4c718557456c7546d54646d54356514b576d56304d054d414c45c6d149456c65552554dc474b3b0cd2b8921d4560e41f000446b01914d7495b54c7048d771457650d44c45654c5b44655247542d4575565c544c655c6556414d5154adc605552414476c55560d50631c6a555636c558c745455c6390c82ac8e1c4550e81e000443cc8c4c16554568c16554558d4546d4d45506d076555491452d6c454945c554b7148d5c4644c74563765164625545d0c12dc714474c54d5462d451565514b15494d378c429c8c1c0520e01b000440ee54c4540c71c6246a475c62551749554c634d158c6542474b074a45549707459656c631c76d6461461644636d51c611495654c552d74c54d6519651c647514569380c72a88e1cc550ec1c00043e0e1560557143654954dd25d558c1d4d707694d658d51549546854c655647554c06dd2c4b65553546c15656450d516d45458d41c6d4d5174d8d550c0749554c154d39ccd2b08f1d0550e41a00043b2716518d45dd165657718d450563148c55c6448551a56d46b06dd48dc4d641c54d6d445344c4d50d44da5d4715c6c4dd4ac5654558d44d2d4564656d9554d456553a8cb2c4961dc5d0f01f0004383d8d54c6d15b1685d14535c641c6544ad5c5625515694517456c65c654d510c6c54d0d55d4565c63548ddd51a4511447691658d548d544954d255c4748c52414c538cc52a48d1c0520d4190004355a else 0x44c76d44d74525574742d56b45d556d40dd1d4d1d6545855445dd14944c14dda47496545d765546565a555d4a5510d555d4c65615556d14d2d465d54d7056dc43d0d52d4971ec5c0f81f00049017c4c558d46c6b17652d5142476d50dd6c6d0c534d6d4545b6518c564647656d0d46416d3651c56b1646555743465d6114c185d754656d254d54558d47506d44653b4ce2c0911d0570ec1c00048d2ad651436d5535474c6d1c616d65c4c4c52dc5b456254dd4d50765c4d1855c654315d62d446551d7454c6a55475652c716c6dc546551ad636475c485c74b5145253c4d22d0941e05a0f01d00048a396a555d46c714d548c71d0c4d74c5437465d51b476556c6512c74ad454d355651d94c65c45762512474c6d1568dc65c655316574c55c74dc46d34c5054dac1c763ccd52dc971e45d0f41e000487468d554ddd0c4906d4c74c74b12d4d744714c6d71855634c654c756914b56c44576563154b56546565d4c12dd718c651c56b06254d2555854a474d254d456543653b0cf2bc921d0560e01d0004845a55540d6b54d6c714d556a54855456915560d5b6c45c6b5474d56c558c556515453156356c7145855474d554655074b54d70774c44da444d5474d55652dc654c53bcd12d0941dc5a0f41f0004816b254d65c65546a5d18540c764637644db4d4741710d56c5564651b54d635460c74749474d471d4d44dd4ac7546254d4d18d55636c65a565c4254965742dc575543b8d02cc961e45c0f41e00047e7dc56565453168dd4255746d8dd542554458d5255d69714dc6475574c74944c765174514d346474dd14d2476d4c710c5556365758c7545ad46d854c5254dd715c73d0d72e4991e85d1002000047b894d57562d46a45d554345c58c6dac176d5154344654d71dad4545634c6dc685d61546a5d456c5c562d45451db45d4d114c6d4c64565b65560d1dd425c4d6115653c4d12c8941d8590f01e000478986d51db145d4d5116c74255697546a4646b4455a5d45116c656554d8c4d58d44d4c616d4314ac6574255156d64544c5652d5c131647685d49465435176d8c56d13a8cb2b8911cc570ec1e000475ae545546444d314d56d516d546546d85c5710d740d65c755749525548c4d2dd1c4318dc5d45d6a4571c625c5560d514646535456255760c55d4354d516c451c62d3a4ce2bc901d0550e81c000472c5c4c4d34c6d6c4591c48d41d637554b5469644d6d446345634d555654c5585c59644c655d8d46d45765512d45a54b4d4d6d48512d45c7174c15ac654b455605c13acce2c0931d4560e01b00046fda2476c6c75445d749465dc18c55c6556dc55add48d565150d574c6914d5d6464531ad5555496507576b4c45495b4d459125d14254d74c6d4d5b4c4c6255658d543c8d32d0951dc580ec1d00046ce8956c454954d8d5d4d465b1854514d155695c6a44d74d51c4c56d4d515c4c534dd1956546562571d62d45c6c6d4c45136c1c6556d5154d517614c5d545456c1953b8d02d0961dc580ec1c000469fac574916b64654a476c56c76d516d064156d4c131d454d54a571c60d7464707452d6c4614c745554c68514dd9655635574965154b75456d4c44575585d75246c73bcd12cc961e45d0f41f0004670b4d2c1d2551d46dad55615562554a551d574b65471d0d16ad516475454b707651d548d534d1d647540d45d3454c4d637076c74d465546d4d51b074a47750c64653c4d22d4951e0590f41c0004641a) else (if g < 26 then 0xd514d15da5547451c4c52dd655557641d655552d4b5465c54ac4b56d44756914b65c55c6ac64654c065dd655c4656b130562d7456dd148c544c65565b47615253c8d42d4951e0590e81d0004bee0d742d0634c65c5494c4c654c4a55d2dc6918c56c6596515425465b174d63646d4b0654c757542c645740c52d56c495254d54c645c74d25c45694776354d716463a8cd2c0941d4590f4200004bbf6254654c714d855646c6d8d456d446525571447496d452555a548c765b185454474c76c654c4c6c6316d474551d2dc5244d25d06d07434d5d6155611565b6c6463a0cd2bc921dc580ec1d0004b90e552dc7496d4d45d55694d5654d855c4d49646d95476845a55554d654634c47425c4d15576d4448c744d62dc55d568d4449074dd4c5b4c6c48c635574c51655253bcce2bc921d8580e81d0004b61f4c4576d545c4c4c5691d646d8c5554c70562456d5142d1d548c56d6854c565d2d7475451165545454b704d0c4c749716d5c4435565ad5154d4c51563160dd1963a0cb2b0911d0570ec1d0004b337d46a41c6b5456b46456d54c54655637546dd6c6546545651c4b6c74c6154c65491d62c615756c54ad54c4b50c76c4d45655256d74c49156d41556dc1c454d55c3c0d22cc951e05a0f01d0004b047634d45491748d715694c65c6150c476555690748c74d43148d54d558470754c74c62d56314d4d14556c458dd45dd614d46c60c574dc48d5d51d251c6c74d16d03a4cc2c0951dc5b0ec1d0004ad5e5185d712dc45c4d6c646c535c4568554954dd14d25c16d352dc162554655074d65435256c71c644d2dc46545615461548d5dd153454d742d07436d6546d556553accd2c4921d8590fc1f0004aa735754a54585d4644d5069554dc4c525c5c6d5c5c4b44c65514d25c543554a554549654dd4a46db715631245a44d58c4575d40d461474a554d56c76457565637143a8cd2c4931dc570f0200004a7898dd4515d2d5716c656b0654625c554c6b1c6244b644c496c6354c45b654551c6856d4544c546057625690625c7655b65c468dc652d54c5c494625d515569654c39cc72ac901cc580e81d0004a4a249548471d74da5184716c6571d8d5514a5c1a504c15c76d645558d654d51554d6b4c4a5155ad454d515636c5614625c5c562548d571a514768c76565056b45543a4cd2bc921d0560e81d0004a1b9d6d10d5647168c45c6dc55d45c65a4463564654b15454dad51a545634d45d5ac64644654c1568c654d514c654d055d2d4768c55d2414d71da4562465c1d65da43a8cd2b8901c8580ec1d00049ecf4975c625d558c744d551654dd6c064143516c76d176c4c6c4dd49556c5310d5d585516514768c5596556d74354c6565c6557636d45a45456558c7514d544c5623c0d22d8961dc5b0ec1c00049bdf5c4dc6dd45616517634c154b505d55a4558d474d51d85d656d316d05c614565556444d44ddc46d5c4d6b4d51c6d6554d516b1451c754518d71460dd55451c5623c0d02d0941dc590e01c000498ef5746464758dd452c5d540c74c714d3556504b74474d7548c155631c6dc06d4571d256554c4d35748c75565d56c62518c750646d554c54d516a554845dc4555d43b4cf2c4941d8590e81d000496025716c5c4d44c62c1db04d6545d85d56a4595654654556d5548c5c4d41d65d154d16c6d5657545b46a5d544655da5d1d2d1c769564565497154d745c5d4c655d93dcdb2ec9d20460100210004930b else 0x5548c4555da46dc53544a576555d8d560c54d7452dc655c6475454d5c4ac4d742c7445d56356c48c5565256d4716554656d54954d964556542c74c655542d5453c0d22c8941d8590ec1c0004edaf95c68c4d5645575655651dc4d60d4d51d36d45ad5d51d2c54b646554c76dad45a5465251d4d654c1c5646965417543451574db14d5145d0d564756c63546c48d3ccd42d8941d0580f01e0004eabc51d6246175c4a56c6d46d5474b514c158d576d06474d464654ac4d6b454d54d65c4d496c1d0d456b54c65354551760d4c1d617155495458d458d6461651c436d3acce2c0921cc550e41c0004e7d154484525d13545ad4c6255d1846d8d45c5469525496506dd4605c554d51d65d64747696c4d55564456d065542d625465c06dac65c4d54dd25c474d312465156d3a0cd2c4941d8580f01d0004e4e914d70562d555416544d65647691b4c6c4b6d1d2464525546d44635644d651525ddd1c4c13545765457465d05d7696c7654944d8d6560c65d54d5076304c74c623accf2c4951e45a0e01b0004e1fec4d6556565d4c456c55616556d8c46c4c56156d50647654d05d45c605dd16d56555ac1ad5555654651c60dd1a5565415d425510d6d846d1245556595456255b63b0cd2c0921d0550e41e0004df1251d6554749550d742d514d95474c5164574365154345558c6c4d6574558d4c546dc1545c4b44b1ad5646054525d6c4c54dd45065d356d454c554c51d65d655473accd2c4951dc590f8200004dc2760d51b6c448c6dc6170644d6d54d0c65ad51ad51d54a55458576a5652dc514d51491c6c6554625d5d5055c4b65549525c4c1d65544c646a46d306d548d5c51d63a8cd2c4921cc570e81f0004d93d5451ad45a55625456354d116c45c7506542dd5634c5d6144d19644c4555454d165ac459525c625c55574596c65ad456c635454c74c4b64769651554b46c56d4d3a8ce2c8951e85d0f41f0004d65325c4ac4d354d4c456916c615540c65c465d56315d4c54b5254c62545d94425d64546d1c4d56557156d85685746556476594c61754d2d455ac6506c654dd0c4553a0cc2c8931dc590e81c0004d36b6d574a51d4d74c625456d144576548c1dda54c536c06457124656d85d51b574575c740c46d0c75474b7451d4c7174a54c1d0dd45b4c65707691d6565b7148c743c8d22dc991e85c0f81f0004d079c65a4704dd68c744c77655545571560dc4496d5545a5c16d4d512c754d244655574c454b4657644c55c56365416d6c46dd2544c51d2d4554d54ac1d58d48c5553b4d02c0921d8590ec1e0004cd8c6b444763474565d544d545ad4c65d62d4515496555495dc4d65651d34d514d451d0d4574d456c154da552d54ad455355615574c134c42d4d54c5c48d54c605c53b0cd2b8921cc570dc1b0004caa05745ad57654da5c6c6d15d60c4d46355544634c1c4ad5560d5651dc4c716d556b544d55b4c456946956460d74c616d54974c6b45654977165c4c49655d85c5583ccd12cc991e05a0f41d0004c7adc7160c754da46476244c574977076c4d8d54b6c55651c6550d476b56455741468575565754c645646d58c4c4d555694c634d06596d4957485dc5b5554906255c3bcd12cc941dc590ec1e0004c4be6c6469474525554d19454b65434644d5c5dc6854474956d5536c4d4d25560d4706d474846dc4c745c658d44ad751d6d65565d4551568d65647196d17425446463b0cf2d0951dc5b0e81b0004c1d2)) else (if g < 29 then (if g < 28 then 0xd1d545658c6344574c6b15748dd1d344d745506d918d655577624574c525556d3154974dd11556c165c6b50745ad18c56465616469754dd1574da55156474d513ccd52dc981e05b0f41f00051c9e4b1568dc4da5455ac074d45585c1c4574654dd8d4584654c558c6d565554d965d5254545ad46d2dc1560c5546b16474b4d4d657156d45525d5255125c5d48d543b4cf2cc971dc580f01d000519b191454b456955545c716c474dc4c7468d55174d546174d5556156974c6d0d51c65562c48d41d625760d4d25c556c4d525c465b0634c74c4d5496465658ddc45c63b4d12c8931d4580ec1e000516c4b14dc5976c17494549554d55c62c14d51dc4dd4d468dd15434c556c54742555dc761654856c4d645d2dc5546d54a574549145c42d15ad46d152d45a5c4554ddc3c0d12d0951dc5a0e81e000513d46d556c611762576585c1776d25496d56c56d4d34d74965456db6444dd4d46165d5a50574c5549646d36c155655d05dd12d454d2d6954c5774358d54645db456d3ecdb2ec9b1f05f0fc1f000510d940dd4c6914c715685d7175696dc71655c4c125545906d548d5450d574c4c4b6d4d164574574c656556456b14614dd514d34655158d474d254d6454c5546c696d3b0d12b8951d8580f01e00050ded45c546c765d34c46d51b15768c434c46551c4c6b4d5c646a5154d34c6dc4ad6465965d6558d14d54446955254c71491654d51549576c17656354630765445d853accd2c0921d0550ec1c00050b02d54654697148574c63156157154d6946dd41c76dc1c654d554c71d254d4556350d6d45556568d18c1d556154636c4b4c6c4c4d4756c4d54625c45754654d156b3bcd22d4941d8590f01e0005081357148d77424565d50d655541654c7555494d5495460d51c6354748556946d96546d1d4c6476c13456d8d450d5c5454d4d1db06c65d51854d6554c716d74d43073b4ce2c4961e05b0f81f000505264a54176c075697654946ac550554d546356455652d658d54554d2c6d65d7048d565431c6d74454c1dc625555465465b1c45685576d855355615704d646562dc43accd2c8941d4590ec1c0005023b65916314554c6364574374c52c655446a5c55451576251b6418565c4356d074d46d54971855496514d857740d75c6c4b6414d916855455556549474d2569454d398cb2b8901d0580e01d0004ff5585d546c65c6d5456c74ac7154856c5154b1ac54c577625d44957062474946546d540c571a5545b651742dc5b15434c4d571650658d51745544d4c56d2d6d45dc3b4ce2c4921e05a0f4200004fc6849654d4374569555436d44d1c4554971d54ad5c58d4d45634d65646155650d6a555155695b4d54c5d7568d5b4c4591d4c654c7494c48c764659655d74d45d71d3d4d72ec9b1f85f0fc230004f973246d45c4636c4d4c4db4748c558d5515c654696d69554768d457635556474c6d8d5c14d4c546db4c454d56c7706adc653554c1c56317454c4769474c6dc465963ccd72e49a1e45b0ec1f0004f6805546c5558d4a551a51c6551756456d45434d74adc55a5d659716574d444dd4dc1d54c6c556516d25d55c4d8d44d6558556d50655576304c5d0d514d7512514c53c8d52dc961d8580e41c0004f38e65d5a5d5644c474da5548d64658c5754254b65c641d2dc15c6c5d45485d1ac74c768471a55c1255765d85425d1c65da5d5051585c6dc46d14463456dac644dd13bccf2c8951dc590e81d0004f09f else 0x695055654c4d14c6dd2463714525c7554b1ad5546314ddc65455654d5b456c4c176dc457456c655946556306ad550749656d25d1c5651d4d5546476c6919654c3c0d52d8971e4590f41d00054bc76506c7496c6365d544c655545d6536c16c656950d74644c455655c6d45d247156b4c544d56a5518d5d611454d4c717456d519175614c516d55ac4dc651ad555c3c0d12d0981e45b0f820000548d76246556dc6d45b17454c554da5c46d4545b657646946d16d6d0d4c65a55545a554568d51c75694d505c565d94d646c6515636c646d54c55647152d4d5456c56b3d4d52e0981e85b0f41f000545e25463174d4d634d654d25c4c1d754a5571765435345d4dd4551946d0d6d45254654ad558d51a56c15431d56d56d56914b1542577455d647771485574dd15554253d0d52d8971ec5d0f41c000542eec75b54556557646561465575c6c68c658dd5456d2d5559644ac65d8d554c631c6b456ad565c463174d2555456d465b456d74c54958d485d56554a5c74485c1d73e0d72e4991ec5b0f41e00053ff66d0d5965c685c5596444d706c754565ac56474d714d44d0d556b75c4d51d65446d52d44647554d545754d454c462555c6546355756554d656354d15c65574d443ccd42dc991e45b0f81e00053d03596d4525c7451d2d554d4dd06549454c6d435b6d5547696dc714d316c6556377446d45515456c154ad5546d06dad4d24494d6591c74d651dadd54d650c614d5c3d8d72ec981dc5d0f81f00053a0d515765ad46c44d46d154554b516d51da551655558dd15765b7074c658c518d56d5ad5745556d431256354c474d544d5c4b4d445c6c658569655435554b44a5dd3d4d72e0981e85a0f01f0005371845454356504ac5176555d4dd43654d6b074245d345c4d25507765945416546c65594691765ad49148dd455c76d5156c56dc46d0dd56356460d5555856515654d3b8d42c8971ec5e0f41d0005342a44d5465714d45658c1d56355c6d74d41d6314965458c574c6b14d314d476c7454d8dd59554c4c565694d707565b565c1554b6d514c65c56b1436c7156d8d63553d8da2e89d1f85f0fc1f000531344c74ac4d54dc5635474c6dc56c658dd495d4ad454525c5c4db4dd53554c544c635656c76c71431c4c71c75697516c1656d46c558c706c65c6585534c6d35434d3d8d72dc9a1e85c0f01e00052e3e74c775154dc62d5063654754256165c46d494c694655768c75554d6171548d54745445ad04d7454c4d50d74965c568c5650d465565c6d158518c6556c7474b563b4ce2c8941d85a0f01f00052b512d555445d748474c6355760d46514957456d46c5545d1c625c6448c71d562d6304c076956dc495256d8d4d5155ac65c64562d5d54462558c56c46462d55c65d53b0cf2c4941d85b0ec1f0005286558d45714c654d45691d4c554c7456175c4d44b4d5365c44db546d4474d46d357611d2c646dd624485755576595457554c748c71da55615562dc646c75154c6573d0d72e49b1e85f0f81f0005257146544b557568c5546a55d18d45d625d652d56c45c457558d62d15c49656c6171d4d416d7558c4d56974c4575494685d4765517654471574c46c5574b654c6c643ccd62d8971e85a0f41e0005227e656177465c654d3160d646c655d255654d58d5495d48c585d74964574d4a51345c63646d8d644d5d4954d54c6d4531c485156dc5543455c6c74644c4c55a518d3b4ce2c0931d4550e41c00051f91) else (if g < 30 then 0x4c06536d4955458545ad544585514d2d55448dc5d651c6476d5650d5658c65d515454b654974c4454354d146456514c756c4754b65c52c4d56d0650d644b4655398cb2bc911c4560ec1c00057ae5646155ad4344755644c50d1765365d51c6d14dc1ad46c5304c6d17459125d5b54c1445d45b14462d4c74c5546d45658dd1c655174c4455636c64546d54d556473a8cd2c0931d05a0f01f000577fb425706554744465ac7154dd1576517497556854585d58d414da545d4d4c50d44d718c465a551d646d54dc4d7545174d7136c456917646d4d25dd4d431d44ad653c0d62d8991f45f0f41f0005750b2d51d5496c69656d0d4d6555176055563564656354d5ad5454d1c456c514c5da474c65c455574b6465251d4d0d6b45d1c7496d6c4dc5256c6545856dd545c6513ccd32d8971e85c0f81e000572186d51c65d658c4dd5556d456d0c6d5654c5d8c6d74b4d55562d4a45354c56556b14c6574457636d54c716c65655add4c747634d74c7154254c6d571a46556d1c63f4dc2f49b1f45f0f42000056f1b47076955458d6476c74b6545d54ac68d51a465c74c6c596545d48551d6c6c74d64563176514d05d65d65497546512d54c6b16554d4d4d755c56b07634d6c4da43d8d82e09a1ec5e1001f00056c256d2555465d4d2dc1d7458d51ad545569651c616d434c71d65558558d65c5dd25c5568c15d740ddc44d0d565d559457458565556955544656c7516914c6c6d5453d4d62d8981e05a0ec1e00056930d1c77625d1244c635554a5d56354551b6d4c65b74c6adc454dd0c70645255d46a5dc55d645a4654c6d8c65556d91ad514c4dd0635c6a4765c745246d556251dd3d8d82e4981f05d0f41f0005663a456354c5652c564654568d51d36465b185c656456556c706dd44b54656d54c65254d8dd4b54c6469756c436d5c65565c54c1455ad6476dc554d517616d4556513ccd72e49c1f05e0f41e000563474d158dd06d5744ad74548d551d8c644da5c7145157655554c75652dd55554846d5154916d4d6548c65655b44d4dd55554b4c59556254d34d556560c5596565243c4d22d4971e05b0e81c000560565465d765c1ac574742d0659574c71944d62d510d6596c7654d0dc6a5551c45d46d0d5a4565d1631d56465d65855156574650745546dd611485dc5d84656d51963c4d02d4951e0590e81f00055d65c76855474a551446dda45637174ac525c55646d54c1dd4d45c61557695856d416d50c5d68d44db454d8d54c4d556465c1d2c1542d4c6555251d454d5556543553bcd32cc941d8570e41e00055a76465d518d514c158c1456d5560d518dc5558c65d50dc544d7435c49656d54b5148c616d454d46585756506d254754515d6b455455c4dc71c6dd514d46d34d46553b4d22d4961e45c0fc2000055789685555561765156a475251d54946374556d0696d496546d516d54647474a5518456576414da5c5554d3457456da54351ad46d4514756a454971645b56c4c636d3bcd12d0951e45b0f4200005549a468d65452dd456b06546d51d0d54d96c62514d14c165d6454db457646d14d96d45ad47558c4646c64746dac55562456d4d58c765d5616c62d5434c634506dd253c0d32d0991e05b0f01d000551aad1d4c545656b45c465d165d2d18d474c6465596d6c474352dc4d5d54574c536d74c459465d45d740c5256c4d8d7506555568c5552d55458dc1da465917644c4d3ccd52d8981d8590ec1d00054eb7 else 0x437651ac6306d58c6d56247156c7154b4c6564525c652d558547496576247154d6dc134577454946a5470651554c16c764605545495548d545ac434d634c754c39cca2ac8e1c8530dc1d0005a95a6b06c71565c46d460555d44551651656c56b068c65485d46d5d05744a55615574d30565445463554456245c6d12556c5054c6d8c4c4d14d74c451da5c1254565384c32a08c1b4530dc1b0005a679056d4346551435c45744ac4d05d62d46d1524576c4c7049465ad41c451a554c7456449074d2554c52546452554d12d4d658c4c4ddac125c651adc54d14d454c737cc52a08d1c0560ec1e0005a39a4745846b05625c65712565a54956c6d14591454548c758c65c4d62c75d460d416d544955c6d54d056d47154465634644add1474d5554b1560d446314d555244d38cc82a8901cc550e81a0005a0b774c0615b6c4c07496d6555565506d14656452d474c6ac56b6dd516c6530561148d554971c6c6dc1d65c60d474553060c74c5d447696d5645564449456ac553453a4ce2c0911d4550ec1b00059dce14d06554d1c4b70605c06355a545748d471d49456d05d52456546463456b4563456c4965744c1d0554d454d4b56448c51c6c7585d704c158c754c156a55185d437cc42a48d1c0550e41d00059aefd61476c1b745654d246245a45d654365c755637065a465d455c43514d14d555c49654c654c6d55496548d51437456304b74c6304c5460d6d452444dd51d4c125394c52a88b1b8510dc1a0005980ac525c7176504c655d3048d571d74518d55452dc491c646d6543714c6c14c6d1465a46dd518c45763556d454741774425c554c744d36d45add1c45946465c15653acce2c0931e0590f01c0005951fd6a44c6d65314c6d462555254554ddd651851b4c6564644d11ac65c465d6d7156c6c4d0d6174c4d9656c644d554944c4d64615d4ddc55d244c68d5704d62d5463b4ce2c0951d8580f41d000592325c60d4616d4c496476c4d1d5565706444b6545344c4d4556952465d565d62d4654c4374654c6550dd1d2514d4c49644d58d52dc4d54658d5530655c4545658d4398cb2b4911c8560e81b00058f4c4762d1d5ad544768d44da555c65c65b46345457743545c545446555c56554655754c4356c56ad5c455154c71c6dc71a5656c45494c6a45d4475145697556c56d3ccd42d0971e85b0f02000058c59685744c465c7497554d563164776514d25494d65376555c4da54d549174da448c54d558d455761554c6055754c62c76c5748c15b65174916d344c646b54dd4443b8d02c4931d8570e81d0005896b45ac1dc6d485557169460556596c4d65a5514d94dd4d25630644dd156db474c641c69156db6414545c6d2d5146d42465c4634576c77165c42d4c7546574d14953b4cf2c8931d45a0f41e0005867e44c45c62d1d2dc154956554c496c4d6465d48d5141656d74d514d1c4d7065d8c145156545714c6476b4c656d51906477496c19654d54ad55465456d4c143552539ccb2bc911cc580e41b0005839714c45c6d8c546d24496510c717656d454c458d4d0d5456354568c745ac4ac51965462d4d54c55646554b646b14d4554451d8c6c715485c4d1d0d4dad48471463388c72a88e1c8550e41c000580b544d651d2c5646dc4b716d4c4c455654c656d445554dc4565594685454d4d5d2d45254d55465c7746c1494749074d2c4d555434c1d4d543656c548d45ac6d8d413a8cd2bc911cc550e81d00057dcb))))) else (if g < 47 then (if g < 39 then (if g < 35 then (if g < 33 then (if g < 32 then 0xd1ac4b154d546d85554d5747697555494d5174c710d52464634c15ac1456d5c5556c712d4d4554d3564654d51565168d450c6552476d5565554914d45d5556443b0ce2b4921d4560e41c0005d7c7c654d74c650c4d4c5255646d556b4c6d446a455d2465c7543148554775490656d454c5dc694c454906d4c5545554c7494c14db544748c597654ac4a54d5485d4398c92a48d1c8550e41c0005d4e1c655c6414c6d45a41762414dc44945c46d4c6c4da545a44c4d2c454d71460d48d1851d658d515634452504c47646d04d11c656c64646d13714c74d318dc14c45368be294881b8510e01b0005d207d534dc4851556918c554c706d36c4d4917646116b5054d518dc16d0d75241574c1544716d158545d47646316c750634d4504db065454ac54c18d154a540c65c4374c128c881ac4f0c8190005cf2a6118d4d1c45c550c696c44556c4ac561574d2554745585c625c5156a55c1690646c646d54dd4d1a55525454b16c654c647060dc505c4d4ac1b4d450d454748c7380c62a88c1c4520d81c0005cc4a4376452dc556974c44c54d45c6256b54c52551569514adc4c1d8c655434d6d0d646d95456c651d856c4d4d516156158c56dc49454c654c6a55747655454c76d43b0cd2c4951dc590f4200005c95e5560d1dd854ad462456d194743454596c4658c7645d45714c657445763706dc485c076c1c4ac712c4645631247496dd641494655d4c4c6304b65506546156d25388c52a48c1b4520d41c0005c67cc5056c4d1654ad5061556d540d625c658565ac635651431549655743456c74d54d6d174b5d548c6d1445054d54d7616d565547690654d5546d54d196dc454dac3b4d22d4991e8590f4200005c38f16d34d5c61574918476c45568d546591631545846b58465463654645c740d554d514b554c65d55542548554a475557635462dc6145644dadd4485d4461554b64390c72a8901d0550e01b0005c0ab44d5546d8c45c1624706571576b04da44d450c458c6d156d8c654b6576414b518c656c4dc5d56414a5c4c55a574c65a551c451b5176548c65146ad5d4d6dc4d53a8cf2c8961e45c0f4210005bdc144c4c76d365d4d25d55485c4c57174c7168c15c6a456a55554c625555b454c6b04c6d5d5d36d46d06449474c65754646dc6d4971745744d15457456556976c4d3ccd42d4991ec5c100200005baced655574b654d0d46245d244d65c6d15b6c460c4c456847554c4d71a46460c74da5c4c5c6a44db04d25dd71a504c074c565654d654db04847696c15616c74956d3a4c92ac911d4580f01f0005b7e56246c5544646d5746584658c4455c454add54485c76c6312574c65ad5136d54455d54d5185c16d541465add5456c4b4d650c696551b451c4d5565144d5474ac73a4cd2d0961dc590e81f0005b4fc06b45c42d1d56365c12419565574855655554dd15425558545519554d7065454dd4ac514d91685d546dc55d457714d0c646d4d4d8d55174ad416d3164744654b3a8cd2c8951e85b0f01d0005b212158dd448c75562c765846dc4b1c62dc46d8551c4d347437546454568c465c154b5ac16c76d55555635654d2d4d344544c54256c70745c65645540d55611ac50539cc92b08d1d0520d8190005af2b4d54552d049754d625646d1d4646d154596c4d170625d51646514d16c554a5434d556965c5d5636c6d0d55c6545744d54da545d461454d3455c5631d0c68c7153a8cd2c4941e4580e41d0005ac41 else 0x4c646565d5525d452dc5556114b4d5445562d5465574952545c6c516c554ad51a5655556475d0dc44b4d756314c60d556c6dd6471345655654c125d5556d4d553c4d32dc991f05d0fc1f000606e78d551b15425446d1c62465d54749476d310d57162448d51563645d4dc1c748451746575241d74d2449062dd575576345d546d51651536d5557615749474165c73b0d12c8981ec5e0fc1f000603fb47685dd1a545c654d6574554d647594d5574d4574768554da44b7545562c6c6dad46c754d4d44d11452dc51d25d6c1dd85d456d185d55605c56365454748d4553d8d82dc971e05a0e81d0006010551ac4d656254c71c7456c1b465ad510c476525d54da4525577048d6d5548c719654a46476354d4d555ad4465b74d56c554b4d546546257455917494d5154d2d13bcd22d4971e45b0e81d0005fe1625d14b75074d45456b54656557647554476c625456556c76554314b7456a558c655a5dd506251563565d5714c654c763744da44d6596c4c6455d4d57454d2c4d3d0d72dc981ec5d0f41f0005fb2251dc6a475454d56d56564531c56246d8ddc704d5d542d549564714c65c6569454d6256371574d4c54651d456c7544d4d256d54d1b1c6d4446c6525c6d56449513c0d02d0941dc580e81d0005f8326c562465ad5456d1d44dd1d94d504b5647476d46551495564657634d6251c756455a464465d55760dd51652454c755697155659716474c4d16dd494d452c54953c4d32d0961dc5b0f01d0005f541576316a55c65c54c6b4452c7456d6356512d51a515d60dd714a4550d576365c149474d9565c4d6c704c6dc1da5656915494c6d25c55ad54d54d076c6c1c65d453ccd42d4961e85a0f41e0005f24eb5548d54d54b44c4c714d44dac474944b745c156c463455c1da50748474a55549554c654d345454c656845b1556525d7156244db6c62d5c16d155646551d6d0d3a4cc2c0921dc5b0f01f0005ef65656c7156c55654551c6c4d65374d45742d43655451c56db704c6d14d51ddc65d06454d2d476d25c6d4d44b44d56d4914d476974d556b45658c6a557717645b143e0d92e89a1ec5e1041f0005ec6dc768d5c1dd8c16c714525d51d760d54c6351756b45d50d74c5856c4d4965456c55255740c575458dc4d646c531c62465659657436c558d54574375462d4c65553c8d12d0941dc5a0f81f0005e97b658d1654854dc71d2dc06d9744645556d56475c4dc562d555d0d4d65ac6c55745714554d3765d54b65494dc6d45517636d56dc65514d95468c56d96c4d506d633ecdd3009f1fc5e0fc1f0005e68054656556d468c12d77174355c4d6558d5d558575614c1b44d65765c556551d8d4c74474dd54a511574d4adc71d56471c6d48c5635456d44d44c74d55a476ad473e4dc2ec9e1f05f0f8200005e3874568c74d254c54d4974d5556c19714c565adc5596556514656d555ac4d514d0d47755763456a5d55474d254dd645d455c191685d65d8ddc525554da5748d71463e0dc2f49e1fc5d0f81e0005e08f56255196c5474c656165154d5554d3556114c6c56dd25746554257454b71646dc1a54d51c65c134dc16d76c544c554c569554a46d45518d174c70765436d45d63b8d12cc951dc5a0f0200005dda1c750c5434d51c748c5550d76310d64754d6316d54d5175494742dc156b554b4d44d5054dc4d74c651c6d54d45654471d2d44742d5156dd2414556d51d8d4d50d3b8d22d0951d8590ec1e0005dab3) else (if g < 34 then 0xd549554c71d6554485d52dd159654d256d51c549554d61657646d1c6554d49174d34d7495254554b655c6d54c134c5a5c5d416d1ac6543456db4c71454d6c6153c8d42d4971e05a0f01f000635ef465563554b55749715644c6d0dd765615561474d3744d562d5485194d1c76365116d4b44dd85c6c4d3445745758d555915656d05c746b451c65556457156c5463c8d22d0961e05b0ec1e000632fdb1d4c6476c7549474d46152d45515654d4d7454c4dd1d94657454dad414561756d5655647460576255d54ad185c46dc44ddb4d656c42555d8d46554d36444dc73d0d42e4991ec5d0fc1e000630095d44d64196dd694c55246548c754c6d15944c75717625d4549525d14556b45d1d251574b6d458542d75445c62dc624615dc4c4c75965c52d1d5454558d4c4d253b4ce2c8931d8590f01c00062d1cc56c6b1585c074c6c1d6474549065755a5514d47697145a54d568c45c646d5254c6d46556d51174c456c635645476b64494c6c654da5154d1da5d5556156474d3b8d12d0961e45b0f42000062a2e454d46d54d4d476914556561717425d12dc7556d4554b455856d49744d76c644c5c495156374554d55465d8569654944d1651565ad5485d1453555617140c5d43b0cd2c4911cc550e41b000627428d45d65c46c5d3445646d4c56a51855d65974c48d7634d47174906544da4456d4dd5556965d5256c644d2d6465465965c50d45dc76c1b5654a4465b4650c64763c0d22d0941e4580ec1b00062452556b446d8dd5347562d1c654c55653056dc75154adc4c6916b6544634565b1255516b7154d646569654ad516c71774585d51697146a5c514d945634d74d704c53ccd22d8971e85b0f01f0006215f45d2d18d54d154c55d2d4371c765854d6dc585d554d4518d55454d5697476d8dd1ac695454dd8d44c556c76d16c6a46554c685c51da5d546c715625c6314dd563e0db2ec9c1ec5d0f41f00061e6785d50d55d45474c76d5146d5552565542d5525154d8dd51251c7491763716d2547548c4655654c776374d4c5d90646d474476c65c60c4b74c65545d624636c653c4d22d0971e05a0f01e00061b76454d4625ddc156c615adc5511563154d494d6556d5463125c4634d71c6c48d5d5914455c658d454d345514474946d945174dc5314954556554a46dd5474c4c713a4cb2b8911c8560ec1e0006188dac54d6515c48d5c1b546a56554471906dd516525c13174c1c76965554516b74c5654d156d356554c6dd44965763745d76d0c61454951574a476c1b1451c4d6453bcd22d8991e45a0dc1c0006159ec656c605c6d5565c06dd46c445d6474651c6c70651c457556c4345d6c50c4d54d914c65516550768d514d1d96514c554b1c6c7445dc56c44b7456c4c6c616c633accc2bc921d85a0f41f000612b34d515625c5549706c5dc45ac65c5536c56a447659525d56d694d654c474b656d4646595454d45d254c7497056164658d65d8558d45b0658d506d54d7507691853bcd32cc931cc570ec1d00060fc44d74c651dad455d655c4d5516b645525d4dc74c754d7456917654525471d56512d1ac74d4742575d4d518d4715645b4dc7465365c436d5a45575634c494763563e8d92ec991f05c0f81f00060cca5d4c617764154548c5dd25c554d68d4d5553056b156c4dd1c56b65c455c4854d4345655565c6c65c5714c12545a57546565c1314c768dd45a5546b1574d5536d3c8d62d4971e45b0fc21000609d8 else 0xd185754756b4c1c64505d71695142476c5156b1485c5445746542dc4976456d4c76d254165554915658c134d654d5c685dd54375c646c645474c06552d4d65843a0c92b8921d4580ec1b000664d96b5ac4d7458571c74ac645536460c56d8d1435c6574631574d34c70625d1d34c425685d58dd1462d475d44c6c74c4b4454462c574d4456c465d255c5525497463acca2b8901cc560e41e000661eec6514a55d704d3544448d555545452d5ac4d65d1c7496dc07446d51d49476d2516174c6d45b5554d25646dc074c46d415146c65d558c4c56a55465add15d48553b0cf2d0951d8570f01f00065f0249654da41954576448554d65465697154b4c65774945196c5646dd0c655065251b6c156317568c06a5c1c4d710d74976c714d655456ac7145ac4c517658c57563accf2c8941e05c0f41f00065c17c56d4b451d254d464716c6545a45c74c60c7654455454654c751658d464654c58dc65546c5d245462d4b45c515c64552d04c61646516d4d46b65656d448556c6394c72a8901cc560e81f000659322c4dd563454743454156dc4d4da555254c745454474d1d8d46c4c56165754d34c52d55856d5a47056b450641c6475655974c6536d50c654c6d456358d5c554c63b0cf2c4941dc590f41f0006564644c4b5d42546a56d0dc645c656c485c555d42c6dc455454d468c5546c5b4465d63156552d51625d74d2551456c62571540c74b4656c765634d74c585515456d13a8cd2c4931d8570ec1d0006535cc654c1c56b1c62c5476554c65191658d55d7616555556448c718565551494748dc4d2514c744956d4354d645552d6d5511474d4b448d550c65691654d5c4c70639cca2b48f1d0560dc1d00065075dd2c6155a5574565d4516d654718c76965c451554916c5625746976d4d3565c46554d165d18c4c6545d6b124657154c165ac4345d46c5d8d5d5545c48c748d553c4d12c8971d8590f41e00064d84974d476c4dc6d065585656c707425d6d0c62d55547690776555654d641d74371446d51d4c51685c655add0616555d0d44ac5d455556a5555c6c5465706d154853c4d12c8941d4590ec1c00064a936c635525c51c76c716d6546356d5c6255d4d6534634d5548d714652551d4696d7650616574dd244addc154c4d557417164654d25654356c4c5616d654554d7193ccd32d0961dc5a0ec1f000647a06d44695556c44585d762558d55144585575754c6c536c514c554d56b454c6dc55c62c50dd5065d6c496d4b531554c564756b44c749646d518d74d4458554d7413bcd32d8971dc590f01d000644b150dd65496c6c74d344c6458d56c463056175c6465156b12d077655417454d165d554d645d34d64565144d4c6d55548d647634dc765c6516965d125d5652455d73c8d22e09a1f45d10020000641bf65148d6b7157616d5561752d45c48c6dd54c55a55746554dd854658c655d47434d569754c656c6d16d5685d70574ad45d2d506d562456dc4d96507654c65b5143e0d82e89a1f05c0f01e00063ec7d45c5769065545c55146d60c6d45a5d743656d54a5518d55474d8d4d41d6150dd4d1d5625c6585c56d58d44d5b4554c76d654d2d4574ad554748576176c655613d8d82e49b1f85f0fc1e00063bd144d65745ad544454d71dad476946556c4d525465c4658d5556542465d635654dd4c46d45a5c70574b1d4c4dc6b4515c74946c55d45c1c76c6144c74542d4d5d03c0d42c8951dc590e41b000638e1)) else (if g < 37 then (if g < 36 then 0x4d45ad7065856965d554d741645469156dd54d652d6255654d36475545965c17615b14d4d18c65d45ad465625546d2dc4d054b534d544d56554d46418dc156373c4d32d8951d8590e81d000693b26d4c6d0d556d615d542d4164596d455568569514c46dc5616576a5655146556916c71562460c656d2556456d36c1756585d18c650c6d55244d54d4d44d2575543b0cb2bc931d0580e41e000690c6c6dc4545b7554c704d56d060d5704ac1c4dd5714d743474d63160c756556d18555460dc44d4d6b54574ad1c63546554d65d1ac074c71856c4d14d5a5c74d54c43bcd02d4941dc5a0ec1e00068dd7d5656155246a5545d55a51c4ac4c7656c44d5d8c61148dd18c4d49516d548c54d64765763745556d8d54d15ac748c715adc4451d54464565a5c47457145a5c453b4d02c4951e8570e41d00068aeaad554558d55457746257458c6ad54dd07563654dc442d15d4646b714d44c6d971454756a47754d25574c631c4dd54257654c60d1c56d436c6d585d554645476a3d4d52dc981e45b0f01f000687f5c585c6555dc54c62455a55d5d94d654d544b4745658dc18c4dc624615656d0d6c74d556d85c15454b5548c6c5655474b654d57685d518d554b746468c75165853c8d42cc971e85c0f41d0006850354a5558d4546b54556c157685771255146d6c5314d55154b6544d6456594d5c1d655625154549556ac4d6c651714c6a4745565748dc554c6550c6dc54b65d4313b4d02c8941dc5a0f41e0006821641575455476c65c758d474d455d544656b554d254c6d176254d156d41d548d54dc654645774454c555625c6d0d554b5dc4d60576551651d144ac65d6458d71c43c4d22d0951e05a0e81d00067f25d574c5c6d154c4d706568dd146245765c55c6d6c4d0c57656d0d6d5417156314c645656b474dd6d418c64554d5558462c1ac5dc454474555574956516345d6453c0cf2cc931d8550ec1e00067c3554554d714745246c46574769175625c71d25c644c56d42d1854c546d8d54d96c652c550d654d1456c71d468d554647154d54c5add130574965d5d40c494d47573b4d12c4951dc5b0f41f00067948494c50c656c6556506c6d8d156c651954576ac194d51d454c5515654c748d51d56446b5555654d158d514d6115760c56d1654b64596d0754d6464465146d56c53a4cd2c0931d4570ec1d0006765f3514c65546d5636c558d51c654c6545155644d65c595646dd524651745ac54c5056c4d1dad4c56476d444da5d4d4c714c6d546d1d655465c74c6d156551d8c6d3c8d42e0991f05e100200006736dc558d0616d54c745a5c47651d56d50655062d7074971696469505d454b74c74768559754475065d4254c436c1b57631556855c4c4dd4db14c14b4c6556051d0c3a4cc2b4911c8550e01a000670844ddd63154b145c1c65c465ac75562d4d251543454dc654c76462d56314b156c54c75574b0740c1a5d704d5696544754644c6d7431b456b650635254654c535163a8cc2b0901cc570e41a00066d9ac4c765254c6d4568555d6c54c4c5565457685525c714b516c4c1545771556d2d4d41c4d4c56a47591454c75c636c46c4c657646dc68c6b4c634d654d34c6246d3bcd22d0961dc5a0f81e00066aab545654ad51c4c565574c7454b1c425c1d6b07562d506b5462554d1656c6255945556c4c6556d5524652d1d5451654dd12d51574d0d69655465c6345156c515683a8cd2c4921d8580e81c000667c1 else 0x45d6518c5da4644d2d416554d56d0646515b456b545495d654504d35074ad7456b4d654d244d65d5546d0563148d45d44db7455631562dc4655ac16c4dac71853b0cf2cc941e0580f41e0006c27d474d244d616465b525d64156c7516da5554c43556b6465d05545654ad54d6554345691d625d641d24156551b4d516525c534dd07635c454d2563585546d425d63b0cf2c0931d4580f01d0006bf91558465ac646dac56d9644d56c5568d556d4944d5658dc5651d56ac6055474d615556c516c7694d6c65945c435954556354b454c6c14d25d715485165658555c63c0d22c8931d8560e41b0006bca154525d658d51b155458d6565c75241c6556d18dc4dd6c6558c56db4c65c0654b44dd4d8d556d46d756476c4c4585631d2d4d5c6d8d45554d46dc71a4616c62513d4d72e8991ec590f01c0006b9acd58c174d654d0dc4754b646474644b574d8d4465a452d7076965c585c5315764654c45ad46c74465457637144654c71b46516536c1ac1560ddc55b1765c435463b8d02c4941d8590ec210006b6bed4dd4c635714465c654563546b14c756d5558c4d4916856d05c176c71d2c45654d436c454d506d246a46dd646165646d85c56318c165456345656d44855061753a0c92ac8d1c0550d81b0006b3d6c4c7074b065c461556d45154c58514b65743454c4d5069550c76d63447685714c774a54d62557546a5546516c6c54644db4c45976c4455454b7156d50656558d3a0cd2c4951e0580f41f0006b0ee55c657654ad12dc12d4d4c45631446d14551d3646dc454d56c646c651654c714c5a455c6c554c645d306a55c53454307631c631456d4c754658569556dd645d53accc2c4931dc5a0f8210006ae038c4c44c656c5556364655646dd2d45d1c76d34c56174d12515741525d6d4c75455761706556a54c514c65195658c6d4975474d3174545554d7164641c651c6dc3b8d22cc941d8580f01e0006ab151458d56155c6d4d54b4557652d540d5d41476d25c1d60d454776a544c75c74c554c06dc4854d654d0d56510dd15c496564654d170645c6dc5d56856847518d563b0ce2bc931cc570ec1e0006a82916c474d516c16964636c45b645656569168d471a5c45ac4d1542dd46c5556c4d2548d5c71dd4c4c4c6506d34d50d4d2d550d470651354c654554c6c4d4634c653a0cc2b4901c8550dc1c0006a5417656c554558d6c6165c654c5468c55a5d1c768c55646d545d6452d5c4541474d53456d0c65c654d2d1a551c6c56b45516916d1c45746365516c154c5d52dc5453b8cf2c8931d8590ec1d0006a2534dd1460d55548d545530576b75c4c4c1d4c55562dc4c652d14d555254d854c525545c65714555655076d65d554d25185c56a4706d8c45906d4255c69645251d73a4cd2bc901d4570e41e00069f6a4dd64465846b6c652d5456591451c4c7465c6519554c65c704c5854d5d8d5136c505d55655d56565b148d51445d4c60d6c658d5dd1d542c74b7077485656c1d13b8d02d0961e85a0fc1e00069c7c654ac4756d0dd4c154c5c6d6255475635185c55454d14525c5d8554dd44546576d518d745185552504d54d6944c45695556c14c56d5156d4d36d4569554945493a8cc2b4931d0570f01e000699926d4651ac65d65b4d1560dd131754d7455d0d5145318c654d694c756377156ad54512d54d2dc654446314dd246556d18c43456dd54c5247174d414d2d474314c73bcce2c0941c8570e81c000696a3) else (if g < 38 then 0x6dc4c76d5641ad55465451d4d3076b140d448d552dd1c76d25d65515764765c1a554a5c44d8d654476576c6d06c555434d54d5c65c4b44da475625c565446d0d3ccd22d8971e05c0f01d0006f17e715451ad5545076c4d6595476c4946c4dd14d14d55d74d2d4b654d1645d5458d637516c455ac6d44652c6d4c756b14d5d1d5636c4d8c51d6555d4945176257653dcda2f49b1f45f0fc1f0006ee87437176170741576d312d55165d25d1b1446b6d512d42dd456558d54d37065156d5614d6b51560dd746506d4d46dc71c54ac7156151654d857704ac76536dd1563d4d62e09a1f05b0f4210006eb9256c685c751d4c50c14dd4d4955540d41d6d0652d55d4c654c1d8c7174b4c15ac657654c74c74ac50554c697156576350c58c4c74d56d43056d96c49554c744623acce2cc941d8580e81d0006e8a755b45c6345654d554b454c6d8dd6571446596c6545d6a44d246d510c536565c74857176dc65c74450d4d2d5dc4656d31465c53174a56d54ad1344476d58c43063c0d12c8941dc580e41b0006e5b7575165c5354646465946a546d54daddc442d1d54558506476c65154db516d5614645645d85c4555b1574594dd12dd546d4c50d554d6b456569565571494754d13c0d32c8981e45c0f41e0006e2c78d555695654c658d516507574965556dd254450c5646d55ad55744c1d4c44d9654c4658d75694c748c4b4c456c654d8dc718c7056b456db06054d76951c6d4d63c0d12c8961e05a0f41f0006dfd7554251c4d194d4c651d685761765446465d4c42d437154c746d545d5246455d4dd55c62555254965752465b4c52d46d158557741654965c65354c5465d56ac4c3b0d12d0961e45a0f01e0006dceb4d55474b654c6d45556b14c1c4ac4357457695456b6c4dac464707416555434d74c6c1d1576255554a455d2c4dd156b546c1496555d56d0d418dd546455634c63bcd02cc931e0590e81c0006d9fcc4c651d157659455774a4559454d14d56318476c6d4b5185154d7516d74549654d254176c454a54245554da5c525571c45d74556513065c6d14d244b655655443a4cb2b4901c4570e41c0006d713d56d846551631545c71ac7076b4c077655d25c06536c4565594d4c065d454b6d04c7654654c4d5544c68c565476d25c68d496545556b16474c4d5625d12d13653b0cf2bc921d0590ec1d0006d4274c655c656965c5556b4455a46d5425c55b456d0d5154ac6456d6c06d846556d61704c6d54d0d55d34c4504d56b1c5655c6c54d456d40d546594d44d54658d5853b0cd2c0931d0560e81d0006d13b49454dc4dd8556c62c4c63156a56554d37456da5c555631485d546d15d2c6d54d1d44c64694644c5758d4d65156dc544d34d6576475254d34c74506b4dc4c5513c0d22d4961dc5c0f41c0006ce4b576d0dc57454c5c6d546556357644c4d2d5156c55749654d25d5744d8c614c76d251a5dc652c6dc651ac6d35c56255476846476314d554636554ac45d16dd46d3dcd72e0991ec5b0f0200006cb548d16d565116468c5476da55d550d442dc55d4b4d5c6d48c595576954c714c4d4d34763455746d9654dad45456a54a56d17142d5744916d25c740d751456c654b3ccd72e0981e8590e81e0006c86175454d4dc5560d51dd2d425152565549174c65616dd525d658d54d45d316c456c59645d4d5476d4635574ac125d65d2d45adc71d548dc5654146d556c1adc5573e0da2f49d1fc5f0fc1f0006c569 else 0xd74765b6556d25c5454b1451696d652dc5d8c456c7544d255544b747416dc75c454d6d9647654531ad548d57074c4dc655c4b706a464641addc465974c4c1d543d4d22d4971dc590e81f0007207f46448dc4d52d51a55769552d514c65515da44d46d96c6b14d454b156d52d5554c4d14165156554c4c56556c6c14c1d0d41d6a46b74dd4d5b45548dd4dd8555543bcd32d4961dc5d1001e00071d9056c7542d658c436c55adc4d34c06d4c6544465d94d51d5496d5458d5154a56c5574dc625dd4d615c60d47516518d459576c4652551d8d455c42d4c6d4971652d3c0d22d0971e4580f01e00071aa0c5654d9714c657525c16355456dd16554c5d85d1694dc768455d25d55b646534565c554b47646246d758c75545974d75636c1585c556a54c6d9755634d436c613e4da2ec9c1f4600f420000717a765748551d25c6d45d4562574a5d5474c6965c5c4c6545b6c47496d565b45454a54c54d8dd5c4dd5435644d34c76c74c4d514685c718d65d5a55125d5474a54553d0d62dc981e85a0f01d000714b317562dc755d6a46b1765846365542d5115d76449712d56c154d545634c4d4748d7764156d645a5494d6565415d5435c625c1c4915562d54749716b074da4596d3c4cf2cc951e4590ec1f000711c2c549062dc7645054c6d16d54c1ad45144c65d55d54a5574565344565ad43176569518d74c71557636c45116545246d574c65556351a54da47714475563140d563acd12d0941d8560e81d00070ed75ad5644d2450c544d516ddc56594c54655545d256c4d56554956254b654706d554c6456155256c644d54954c4d69656857616dc7564654c55c6514c4c7554d0d3acd12c4921d45a0f41d00070bec4c6544d706d4d56310d47555496d554525dc6b0654c5568d65c7474374562dc1d34c656c650c445556976576552465d56346596d0574b4dd074b655c68c06d973ccd52e09a1ec5f0f81e000708f914c476a563565546c4d5c1545c6c56d1465469644dd6d5255744d5650d654b54d6548c6d8d51d4d50d544745ad4c4d55254c56d4d1d36c4251d6d247156a515b3c0d32d4971e4590f01f000706096c644b6ddd154304ddc12dc74a45a5c74c6c7655c64565c5d16d4365552515654d25c16b4562d4c6596c457415254d51c743554dd1c6555d646d49156950554d3c4d42cc941d8590f41c0007031845d4dd85634d6d19445451d8d5246d51c7644655655dd4d4712554c71574c697174d44c06b1ac56c6556345554d5514749654c5964745455856d4d55656446153b4cd2c8921cc570e41d0007002bc7542dc5351456d544d646d145946b4dd10c6c55854d55c54b6d1525d6a50745d14d4774c1d6176d4d60c656556114ddc712d156c5d46460c774625c615563453bcd02cc961e0570e81e0006fd3c75465764556b4d45d550d5256c6a5551596c6155654d45b44b6465176c74c61645d4571d2545659655d454c7646251c6536c56556568c5458d4d4b706525c5543c0d02c8941d8580ec1d0006fa4cd51d74c7706d416d4155d685d454654dd45714d5c46563714ac16d0dd1545b64743545a504d65c494c6245c6351765b18ddc545d2546d56a5555616456b4d4553c4d02cc941dc5b0f81e0006f75bc7684645b4616c5745c4c55765965456a46d25c5d9451446d4565155c6d04d55542dc1d4c714ad54d74165659544d14d654d244d0d4c53157645d68c6d560c4c3a8cc2b8921d0570e41e0006f471))) else (if g < 43 then (if g < 41 then (if g < 40 then 0x45d48c65c5855714d646d549456c54974c465554246965c635542d574956d1d48dd56d245644c706a474534d549174c1576144ddc54ac5558d64706d8565c6573b0d02c4961dc5a0f81f00074f7a456565c4d1c62d4d176c4912515654c631d65555496c5714455a47556c4c646d6594d4c455456965596c6c6557614c77654a57184714dd446344d7545b6c454b3b8d02d4971e45c0ec1f00074c8c64546964646d2dc145c4b74576d561194d1485dc611c76c4516b654d5646d4462c6460518ddc61546d0dd12d574765d8c6c5574a5549176585548d54c568d7553b4d12c8961e05e0f41e0007499f4310c4dd431451d6c6548d45d2d4c154c74c694d6d8555494d56c654d16c4db54765631446054dc5c644d5d554c0636565d2d48c650d565654c585d65716c4c43a0ce2c8931cc580ec1d000746b75d514c658dd4556146c4b744635497176914d65746d5174c6114d745658d45c61565d585585555742d558d512d56c451b704c6dd5185c14556c6354656d165c63bcd12cc941dc590f01f000743c85506d85544d6356457625c6d8d45565d2d4c65a5074da516c7744345454c659554c6d64716c43545256dc55304d65d45ad45a465c765856965c465c7425c156b3bcd32c8951e05b0f41e000740d91965494548c716dc546476c1c6c1ac6d55691560d75543554562d771c748c454952dd558c7148c45d6554953655556557125c14c6b4515855d55652d436514d43accf2c4931d8590e41e00073dee57552c6d1d46c6556c68c557654d0d54d48c654d51462dd459474371ac4d48d54c694c6d8d5656544554d2551560d5d131c65565c6d544d14d54d6851d85d5463bccf2c4941d8580f01e00073affd516534d4744564715d6d4c5646255658c685d718d55431c4d5647464716576165514d654d1645a5d1b4c1254d2dc5d4d5ac4c754b4658c51774a46d954c474d3c0d22d0971e45c0f81f0007380f25d1a5c6d56247154b4d4d25d0654d54d12d414764656c654536d46d56d44a507456c1595774b14c65c463446d94d4c75465ad5191d48d565b44c717654946553b8d02cc961e45a0f01e0007352154d71554c5563546542c634d55545b474916556d05c6ddc4ad54c4c65556974d654da55154c5c565c714d4554d58c5496c743585c1c655456c14dda54b65c5653c8d42d8981e05a0f4200007322f854545c5565525d6dd246c654d7564644951774ac1b54b6546d4b5464531d656d5d555748d4449716dc5c651954c46c4d74b75654b06b1d4c7654c454d2d65363d4d82e49a1f05d1001f00072f3ad74c65454dc617076c1257476945c5456d95456d55536c650d547654c74d474d4562474c15d74b462dd41b6545641b64762d1647158dc5d96416c56b165c514c3c8d32d8951d8590f01c00072c48554d256525c717451da5c5d562c1c644c591d656c1d657196dc17562d146376c4c65156365558d6514d125c43747455417165654c5154dd94d6dc55da5c465543c8d42dc971dc590f82000072956918d556d495d4ad55154d4d18d5742d16d54354354474c74ac4255645557634c658549746d8dd46dc4d556544d565154c714da4756dd514d3168574d254855253c0d02cc961e4590f01b0007266645d4355564574d0654dc4d345554c7534dc6d5631d0d6556d554946d4625562d5d0d506b1d85d554c134d47485d1c64555254dd55d46d454d451d5a5554d71463c8d52d8961e05a0f81f00072374 else 0x694d454d2555174b14c54765c5458d544d57434d42d50656474d4d9704d646d3154a555568c6d1d4554316474c6d4b45746551d4c706ad544714c4c48dc50c653a0ca2b8911c8550e01a00077e7fd6515254d5d4c51d6dc1d4db454514d651c4556c4c6549185c556d5544c5d548d468c76d1314c74545846dc6c5c6db6455655154dd454354c70624654d5115d53b0cd2b8941d8580e41c00077b936d25c56d458d6c614d506c47634514c154d555d4c6d54748c55c6c55d456556544d4744554b647651560dd54c5b156c5462dc518d45185656d54474d45d2c4d73b8cf2d4961d8590ec20000778a516d16c574c51774354d14525c5c4db4542d4474b45764763149647436c474d8c4c451647554d5655476d256d25c6dd63056dc46d25d14d3143456d25c554a46d3bcd02cc951e45c0e81d000775b675556585c756310d51d457456d4647634c56965554514d596dc6c1ac45446d456b1c658d47458d6d0dd4c714c1d4971563655145d44d2dc654d651d5646d85d13c8d32d0971e85a0f41f000772c4c62c491d4d570748552d51a5d707748c558d64644748c7156d4651b655c6a5c7417156c7558d654d45196d0765d4659651d45c654da51560dd1549477646c50d3c0d42d4991e0590ec1f00076fd46c65465c158516d4c76c6dc6524654c46d0d51d646c5d4c65742514d58d6c4d714c6d52dc16257654d4d8c434d554756ad50635574c50d4c65646b514d574b453c0d42d8971e05a0f01f00076ce448c565d36d454d6468d70565c15d6460d5c563594655496c774569644da475548d517625c65585c16c445d2c56d5476d51d306d4a54d0d47697156464536d54c3c0d22d8971e05b0ec1e000769f4625546d65b4d457456c554c474d2d4654d431b4d56554d5a46b4574d65b51760c1d65546d51655568c4b574c4d4c6c6c635556450c5465ad45adc556575485513ccd42d8971e0590ec1e0007670156a5d5516d6d05c5c4c45d2dd449646b6c760c714557456b4dc46354625574554d45548d54b4636d45c6d7650d50d463156556c7655456c754512576174d4c653ccd32d4961e45b0f41d0007640e14dc6da5c704d718c5576d446d5255154d0d5c614d6b076d4d551451c74d35476534c655ac6c63556d4462556d8461656541656d2dc5a5d454c5d56a55506d633ccd52d8971e45a0f81f0007611b55246b4656c6c49075658d5571c455855576254b4c712d4c71c644c6dc4635474da44d46d15c6556d1c748d514c5c4d460d7631d25c4d71548d46d55dd8c6d8c3c0d52d8981e85c0fc2000075e2b6b44558554d6c4c525dd1b456d254d857546c71d54ad55065651956d04c5657075454b71c74456565594d54d54d4576364554365556565658c6d465616d6d5653d0d72e0991f45e0f82000075b372d45548c6c68c565314c4749754514c74b6c54634c6d8dc54d745755465c16c51565a5d4d655d5484745696c654dc4c545168d656957454ad45d65470562c6453b4d12d4961dc580e81d0007584ab56565944d25c51dd54914c54d5657474d544b71846d1756c656c125dc4d150c565d704d462dd565495a51d4555d0dd546c4c740d71c6d0c6d8c56474535ac4d3c8d32d0961e85a0ec1f000755586165497176446965d704c6c56d9451a555658d6c5635556a46d10d450dd43555634d558c1dd654d5c56545855b644745496d1554add4655a5c516d2563654d2d3c8d52dc971ec5b0f81f00075266) else (if g < 42 then 0xddc62c4c742c474d2460ddc754c50556b516576564654d36515685c49156c45156c6c558c76d0dc46d4855695654555525446d4c4b1965dd07631763506a55063accc2c0901d8570e41b0007ad1c0d565506574c69445c740d51d74c4b4c4b706056c548558c5554c5b4476c54d561548c77436c49565694458c44c4dd45558c4d8c6597456257154856c1c45546388c72a48f1c0530e01b0007aa3a25c46157658d41c68dc554d544d65646513745657514846d41564742dd514d144ac647176975474c6c1c6547064645c6514563556857552d459745658ddc65063a0cc2b8911d8570f01e0007a752c44db451c454b7162d5435254c6549714da5d6458d540c6d0c4b64564745156a5565255546c55115654c55484716d36547485136c4c56d1d45d525471562556d398c92b48f1d0580ec1e0007a46c25540d6563536c60c4dd4554d156c7158dc474c651d5435425563545c62547435744c74dd5459140d754554d65c52416c56d594d44d745b14c694d5537148d453a8cf2c0931dc5b0f41d0007a182db45654dc61651c76845a56c65465546251d4d4554c6d4c54c6c60d54da555ad4d51245554a54d25c5314c6d54d165c6d5434d6314d4d55251c74b455456b7143b4cd2c4941d45a0f01e00079e958dc74654c74d256855454549558c464717496dd55d4d51654d244d55d4556540c5c48d65d0540d454c658c4b14dd5555646b74d654d154c060d56d454918c65539cc92b88d1c8570e41c00079baec56d2463065c56d8c6d4c157658c4654574574c715624516d45ac56414c475616c62577449154dd48d550c554ac15645354d4d54d314a555446d45512d7615d439cca2b4901d0560ec1d000798c7c717614c454a47554b18dd196c65255714d25d6a45554b641565156316574dd4c6c1c74156d48d45d654d644d52d54c585d46565dc636c6c65318c65445647713bcd22cc961e05b0f01c000795d8c740d46d254dd60c6354d6574946d54644c745654554d55d6557564554da47435556ac445c6c4974565d25dd5563554dc65448d55d2465554d85c7446354c4dd3ccd62dc991e85d0ec1e000792e515ad4746d134d156254556a465c644d36c65d5611556d555614d5460c6c64525c7154b7476c655154d854376c525415657555743064565d46c54c655536556c03accd2c4911dc570ec1d00078ffa65d8d4dd4d5743142471496dc15da547436d519706c44c4da5dc694548c7176516476c56d254c154c7540c4d46d7634dd5474b46154625d4d4c74d6304c177453bccf2c4951d85a0ec1e00078d0b9651765445556916856545125d654d545655534c631d65846564646d54946dc6544d24774952c5656d434462546d4d54c585c5254dd456554654b64524654b5d3a0cb2bc921d0570ec1d00078a2345d4d465a5c554ad41ac7706254c651565144dd1459065c65752544d574257514916554d45374554c556c4514d364749554ad544c4b6476c454d62c1c650d563398c72b0911cc570e81c0007873d4d16c705635565c50dc474c46dc4b14c4855474d55554916c5651d2c17644b654d0d50d5c744d5844763654585c554c177425755496d4c4b44d515634d51c7693a8cc2c0941d85a0f81e00078453654c6315611497644769457655a554c125c65946576d516d0742555b45d14d556dc4c505c145b54645b17455476c69154b56556255c652c554d5d7146dc143153b0d12cc931d85a0f01e00078167 else 0xdd49174c425c1b16c45c17495a44c565a548c76c4b5565165446a54531d6c4d5a476c1c54b74c185557497456d40c516db04851756458c54c5a555255554c6d139cca2b8901cc560e41e0007dba50d44d5d4518d165745647555496554255565d45c4740d71b06514d0dc5569442556d55494634d5c5d9162d1554c516d54916854da5496d4565546594c76857463a0cb2bc901dc580e81e0007d8bd5945c71d49140d6d4d54c5b1c65647496516c6c755ac477436c555650dd4c656d135565d85c4554db7140c6b45558565c65056d516d543556354d4558c6adc4d3ccd62e0981e45a0f41f0007d5caa565d65575074d58545548c716dd0c634dd14c6557615654d51c650dd562c1dd4ad545adc4636d5156c5574365562c55d4c51c56b1254c656d3145d6565447503ccd32d8981e0590e81d0007d2d76548c465146d74514974d1854d254551ac6d1565c646c544c52c7125646dd71a5515458c45d6256d254c74c71565a5074462d5554906d54b4c6a46d655445565394ca2bc921cc560e41d0007cff2c55c6314c46575c574d0634d454551c4a5c5244db4d45d05556d4c44c55556d14976456551d965646354d58d51d4956d0562dd5154516175696514c715d48c763b0ce2cc961e05a0e81e0007cd060c44b55745c54d16c7496d446c64658dc1ad4555a55456554951436d15568d51646463451c6adc4245714b554d2d4355416dc4c56256c1944da5c591c625c71739ccb2b48f1cc580e81f0007ca1f65847161476507452d06d54b65d1a556375455694c714d25c7196c4d65646b056b445563454c6b15625125d706d45584656a474551da550c46dc6446c5546b4439ccc2b48f1c4540e41c0007c7386344d646c7558c4da46adc4c63712dc515425774555425c56118c574d647536dd06ac5596c4c65d165d0dc71c425474974d06b4d74c52545d4d417636c4c61443b4cf2c0941d4570e81c0007c44bd45255c756474540c55d434c454c654944d76514c50d56562c634dc574504b7065d4c465174d4d4c1749454c4dc6458d4752d4552d54d5465706a5555496556939ccb2bc921d8580f01e0007c1644c6d4c6c4d34d641458575574d8dd5846531694c650c7646d54ad1956551c4c14dd44d34c6d446555654c585dd068c65d3145d45d4c6c1d60d4650d743654d653b0cf2c0941dc590f01d0007be780d565b4c625554c7474dad14d5513056d4d54c64774ac505c5354d25474b457646d06449514d85494d15616c716453145514c6c4d74ac514b714452c755485d5398c82ac8d1b8550e81e0007bb92574c4318d54ac1854554c6554575a514576447616448d742d1354dc646d4c714571451d4d34464564765154c4c6a551855654d2c494625d1d8c754c71456c56b390c92b4911cc570f0200007b8ae134514c554556c5345074da547065a55468545548d45ac614d74d306a55c07696548d1545c156d15652c4655c18d65c691ac65065569754645464616d18d450d37cc42a08e1c0540dc1a0007b5cf714c57435554c7448c654b6c154c1ac71557436c074d162455a517436d560c64646b116d5651a5c4c46855652dd4c635074a5c4d254d2414d4d4474b654d244d390c72a88f1c8550dc1e0007b2eb574d694436d414d5552446d74c50556d0c6354d56c651946460c65c45585d56d1d655164615d40d7446464656ac544c651d6344547562d518d44d645c63185d4390c62a48d1c0530e41c0007b007)) else (if g < 45 then (if g < 44 then 0x76c45514c1ac55c45d46d3565562c6c6596456574565254d2d4c574c65d636c1c5655906d56d1d25465ac765518c158d5156d56d51d563454d64654da5d517653d4d92e49b1f05d1002000080a2d5b46c716d365c546596d45b44d25d714636457576b165d44c56d416dc6d5476d57154c6b4c61556575d54c4485575316d54b6dc185446dd5a462dc062c6d55633e8da2ec9b1e45b0f41d00080733506a474d5646c5658c65c4d4d44b71d74563165517616554c55c6a5d5915695557634551d455455c5654c5d45514d5d646c656c1d5a55455c46b156d0d54d9143c4d42d0981e05a0ec1d00080442c6d074d5550d54c531a5c1d057465646a5c74565d60dc714b1c4c54c1657456d55c4256d56471da4654251d2ddd1970647562dc5d9456d61646dc45d514d45763c8d42e0991ec5d0fc1f000801508545a554c745c1d255c651db4c6345654b5556d04d34c71656d475c456c54b645d556d616448d7156d94d45654d7456d45514d0c1774b744656444d1d36c68573c8d62dc991e85b0e81e0007fe5e712d076ac4dc6dc15da54dc50c4d46514d47460d644549651dd685656d2571454d54c515468c565495548dc1ac644d44b707459556a446dc454b65415745454c398c72a88f1c0550e81b0007fb78636d4764474c635475656953160d55654d55454d625546d54365565c634c55646b5914c76c54351549065715ad6a470654d51d5563455a545654c530652549653accd2b8901cc550e41b0007f88d56514d914d2d45a5446347549556846474d5c651462455256d2416c55565068d5146254d4491c54ac515434d64491656c06515654974d12d074254c71655116d368bd28c871ac520dc1b0007f5b3562c6c614c614c14554a51d456c1a5436545c18455845655630496c74d48c554c75655630655c4c6576555c646a44c658ddc196c5749454574d44c64616c654b384c82b0921dc590ec1d0007f2d2134d165c65185156c71459145544c74d50c1d75454d154dc65244d75491748c5d146475454c76c437554c4c1496dd1245d54c514c58d45251560556b1430650d378c329c8a1b8510d4190007eff44454d448c5b445474854d54563556157434c569445c656c558465761456d8d456d50d65455176305768d136c4357605124655654c5548dd1ac65c185568c4c65388c82ac8f1c8550e01c0007ed1295460c74c6518c74b51446d4512d14c75074555c6b450768574da5554b6457635142dd458c4d6c454d34452d4563455145d5d345436d458c4d64445765145765398cb2bc931c8560ec1d0007ea2c254d47436548d154c654d55dc4d465c706d45d254d2516d4143455156463746a5c4b156314c7494455756476c6554769656c465d2d40c56d6c56244dd4c4555a3a8cf2b8921dc5c0ec1d0007e742554c652dc1d48d5d1651165745d2d544d4d51a4748c71745c656d46b451ac74157446dc44b18465d19140c476c4d51556a474769464494c4c646c55495545518390c52a48b1b4500d81b0007e45e5716c4256d50616561754585c474958dd54c42d152446965d5245524176516558d554655176c6544491ac554c6dd44d4d58d55c655d549644b5146d65545c530398ca2b4921d8590f01c0007e17857485154c754c556c4b1c6a5c1d4dd85c562555d8d4596d1494c556b4d51c760c454d1b16b654545d7454c4d2d56518dd10d6546555451247746c547434c1d253b0cf2c0911d0570e01e0007de8c else 0xd4c717617156ac57494d554654d54d0d4c42556ad4456150d47659456dc5d1654715425706d156506c655d0d4d614c565b64748d49565565ad570625554847543acca2b4941cc590ec1c0008395dd6c752d1565d75174d516463517637176b44774565354585d64697556d45d9456da4456596d1c655554c574d37465574d14b4d546b54d54c6d0d71462d56c4c73f8db2f09e1f45e0f81f0008365f156ad55757446318c76175c62560d54d545255255c694d74d56d516c6542d77517644dd4c4c1d65d1241774da556556241da448c536d4d4654c5556118c6374d3c4d32d0971d4560e41d0008336e17748c44c7514b456c494c42d5694d5dc74a5542475d2ddc184554d7176054d565d1c6418c65d616dd4d54c56dd456d116565d6d5765c44b4c4b4c57659565513d0d82e89a1f8610fc1e0008307a256c6474c55d45d16955496c56450dd54545d6d06d8c65c715646b4557496dc5748d55c651ac65453506d5655d25d534d6454646a555c4545c4d54d6c4d5a5643c8d42d8971e05a0ec1f00082d88654445d647454b556d8515625571694d745161754749556965c4756365465b65548c6d174c6b06dd1c556364654c65b525d654c74315696d1554c7456b6c6d153d0d72e49b1ec5c0f81f00082a94554a56c154d71545156d0c625d631d247654c715458c4da46d54d34c545154d57148c6d7075654d1254dd5530748d1c7497056514dd0d654c7548c56a46597553acce2c8951dc590ec1f000827a94254d54b7506d560d765c5d45596c574170646555c4d71ac65c68545c7634c558d647554c54d4746b58c76594c6541476d154d704b5644c6c5614d555d0d65573c8d62d0971e45b0f420000824b747636c6c76c1496d496545257464696dc561644851d4d7454545576b4c6a5d534c4d49194d568d51c6555a554c16c1c485d595056d544d5460dd4569564747683b0cc2bc931cc570ec1e000821cb4745c1dd4d4d69754c654d2c571565694d6465c554551760d4d54dd16d456c4d654ac53507765965c554c5658d4c762545658c6dc1d0c62555851545c594d44d3c4d02c8961d4560e01c00081eda6164546ac6d45465d0545d4b5743554d0569451ac54c69145d2c65c5254dc6c554c625574c07454c5d2d4d45ac6d0ddc0748d1dd2541776d0563476c54625d613a8ce2bc961dc5c0ec1c00081bf05565a55c658c65634748dc4c558c6d2d5d514947656d1d056d6055616c740c754d1765635d4625d544656d0d76d18dd04d554355c4d556c6c4d651c6374743453ccd42d8981ec5b0f41e000818fd196d15616551765da55768d71760c1696d471554c76d59176244655965dd1157685d564715548dc4d3456dac4b4d7146d4c65456c55dd646c75431256c6464653d8d72e0971e45c0f01c000816078c74974575658c62574c48d75d44c5ac156c56dc6314955425d5554525c465d55d54d44d494d7516d454b546ad5494518c74d116c5c4c55651c4518ddc6c57453bcd12c8951dc580ec1e00081318ad44c58d6d5965c6c76314b554d56d516c45416d45d6d51c65496c4c558dc56d4d57435556c6c5d74d55694d5655174db5474d2544d64771694776556d1475693fcdf2fca12086010021000810195b0605c754d4a5c557740c5345545d51c6dd555654450d4557685dd15774a5552545c1ad552dc1d36d6476345544c55c74d71d655654ad46d0658c6d4d3765d43dcda2f49f1f45f1042000080d22) else (if g < 46 then 0x694568c545634c646b45156dc714d3154b4c4d617545d6c645536c4a5c5b4563457149154954d944575365555644d704c5c74375a556c1542554644b706965d63acd02c4921d05a0f01d0008687311c646d1d4d051c6518c6dc1554c5756c63655a54d054d655b1762c57744854c074d85452d4c656c6d536d46c5d9154c654c474a471c625d65958dc5a46556c13b0d12cc951dc5b0ec1e000865877696d560c75654c515454d4c497449474dd14b745748c744d6554c176d84655651c6511565d544dd16c5dd8d15436c474c4c154b4d54d58545d46d31856c6c573c0d02d4971e05a0ec1f0008629706d54d65c754654d46c4614c6c546344d6dc6c4b77644d0d6552456d56c195c74374568c6b4c5549641576d51d460d625d455654d4d7065c4d4763746d4749713c8d32e8981e45c0fc2000085fa5c6d42476c1a5c55944c1d76975651765c56d06d4d51d74515485d546dc5d61565546c5659562c7465d414d2dc474c51d65d4d546dd45c65162d51156545c4c6d3d4d72dc981e45b0f41d00085cb069550dd074595568d5c517654d6569574654d56b4548c76c4516594c45d65546d174c4c55d2dc5616d45d50c6d52416b6546054c6b5474c77560dd6597154b653d0d72d4971ec5c0f821000859bc518c65445d56558c4768c519456d74c655154d65c45550d156514d54d71c4575ad07625c6465c4d62d51435d0c4d658c1dc65c6b1564765514855945c1d4c6c73accf2c4951d8580f01c000856d1651c614d76c14954615765c685d5054dc763165518d7454516555545d71d6165c185c1d316c644c065c5655656c6549765431765c6545754c51b5754c52c51153accf2c4931d05b0ec1d000853e662d5474d1d255556dd44c5956d431556d4c56c6d45a5c15ac74464776d2414c6515654dc64658dd4d34d56545d8c6a55d59574d52d44617457616d45addc06573e0d92e89b1f86010021000850ee47454c57154d4d254c4d8d514d2546d1c6534656c125d75c625465ac6257074c1658c761534565d3165655474355762543454d3746565514c655554c65d12d403a0cb2bc901d0560e01c00084e06d70565d0dd4d49454956c546552555d4c557635c611456dc65c5254d2545635647636c06a5556d5a444dd514c1d6c74d43547695574d1d2d05605d63754743773d0d52e0991f05d0fc1f00084b1254d5154dc625574c0776458c476965c655554c631ac556455563554ad46b15d4c4695714d765255456851d462d5555434d658d56d94d6446554c6376518d45d93c4d32d4981e45b0f81f000848211685d5c65d45c65dd5907456515b646d4d36c754c6d45556d4c51706d5651745b6574d9754c4c55525516d2d4dd1465d4d4d5b6444dd16475c745954ad5d454d3f0dc2f49d1fc5e0fc200008452596c574c55d542554476ad71365c64646b516d55b1565c4d6d559457655641c56d5857745654d5d05496dc6c554574574559474b745d17646c5d48c4dc654558c3e4db2f09b1f05c0f41d0008422c645575634d4316c4654d656dd165065549545c6d571d254d745544c74d644d658d54c58545916dd485d53654c71c75634d5744ac4dad45916c4d4dd065585d4d3ccd62dc981e85d0f41f00083f39370654d644c744c716d64749196554c6558dd545d4d05585d46254d1b1c65716c16c45c1d4d577554914c70576c6d555c6a54d37156c6514db4d5c65246d42c63c4d42dc991ec5b0f41f00083c48 else 0xc741647651c45b6d04c68d7659647625c5d46585558455c6545c5d85d6562c6d8d5d07497168c56462d765152d68d54d2d55154d8d615544c6c6c655176c4d763ccd42dc9a1e85d0f4210008979d351654d7144615c6558d5d0d554576a4771565496c1d615754c651974d42556545854965c5a47474952554c7558d5556954c497565c7444685d55da5554543553bcd32d0941dc5b0f01f000894ae4c6465615d8d456d635651556c52c54646c625d546c465c62dc16d9505c4d0dd4dc1c6d4c6554d563125c54776d14b7156d6c544c71760dc55c6d45065d6510d3c0d22d4981e85b0f01d000891be544d65c52d454d45d563145655714d636554c718c4c1694644c1d0ddc5565dc655464576c54745c42dd52456475d4d54d1a5d546c654d3456c6d25156dc54d143bcd22cc981e45c0f41e00088ecf74965c65ad4245554c5a46c7556a5dd5558460d176474568d556558d4dc755654641c647556c5a4765c5d6c4db4d44656d5906556d68c65651568dc4c74525d53d8d82dc9c1e85d0f41e00088bd9c4c425d154c6d5c556d51656d5456d15251563574d4d4c75c556d56d456b056d456c49770654ddc158dd17631b4d4c4569714947656c1d25c56546d54c4c57493d8d92e49a1e45b0f01e000888e35d85d7155651c454c74c691da5dd43654c6dc644b706476c4dc5a565254dd4565d45247762515656c4575556c56d51256b076d54d75565c425c6d4c718c554d73e4db2e89c1f45f1001f000885ea152d44574dc1d74525d44dd651d25543455651c7697546d6c54c465d2d5d712d1760d465c768c7176c4d054d65455b06d54d5654c154c6dc653574c657554d053d4d72e4991e45a0f81f000882f54d65255765655dadc1568d51d36d5135554ad4ad45534c6c76516d16c6d4c70743546d8c744635456b456d594d456595576255594d44d64715685dd165c636453e0d62dc991e45d0f41e00087ffd54d50dc5d85d4562512c636d51d545d1d54b65c743516954d4d55549745c6596d45556d7156d4c71256247076c4d8c4b4c561651c65547496d546574556549553ccd52dc981e0570ec1f00087d0a5646d15d54d64456d555616d45b646d5462555c4ac6d4c5525dc44c556547760c536c514d5449546c655656d16c6474b1d5455156b646d4965c54d4c45ad5d553ccd52d0971e85e0f82000087a1724565b1565354965646d554545d185dc65416d496dd4dd254d54c18d4d54c74d558d45d4456b16c706545c62d506b54654c65da5d5c465b646d4c54756c4d7163ccd62e0981e85b1001f0008772455494c56b516d765168c76c5564544c5605c1dac654655c4d550d56d15476d4d15634d55554646dd516d4956556958d5452d16575d25156525636d5c174c4da43ccd32dc9b1e85b0f01e000874316314c54d5652556585d71454d5ad6d475415d48c655154d605c52dc554ac4db12546d5c4d5654d158c45c7565316c7446b4d41c6452d554c654d8c6d56c1c4c43b0cf2b8921d4570e81d00087145b74654c7074314d54d12dc6b1d542576476c516c47494dd5156b4c65551946c6a556c159644d7456c196c56556554554c5a5c55485c1c65546d4d555156b074d3c0d22cc941dc590f01f00086e556d255714c646ac655655c4a5c552c655558c4685457495476c56dc4dc7685134d569651d256c65b714c65765b6464714db4c645745d445b70745755754d717643dcd92ec9f2005e1042000086b5e)))) else (if g < 55 then (if g < 51 then (if g < 49 then (if g < 48 then 0x4d0c5b455625c5b4d1254c74c635644954d4c556c65565d0748475ac45c5456d4d4543764714c65476c7176c695a564651ac4dc651c65b445c54c645556256563b0cf2cc951dc5b0e81d0008c64b515a55065d51494769465da5c54c546965556d25c46565654d0514d74d548c644b75165546d1c76ac4768d5154d54455c4d4c4c4b7540c7646475548476965743accf2c4921dc570e81d0008c360d14d25446551a54d54c74c65562d196c64651d43455655445d254b646476c4556d560d551dc6d40c6dc6459646c659554b64494d4556a556d7454743465851563a8ce2c0951dc590e81d0008c076c744d0d7458551d6355456c185c42dc585c46d0d51542d494d54d54554d25d6364654365545751646d4d1555636515625d6a5146dd64494d534651d58c65646d3accd2c4961dc5b0f41e0008bd8b15454b5c4c71c657065074c54654d7160d57174dd447552547569525474d46c1415463654c7645164756c54d8c7456456d43556c65c125d41760c169165c55573a4cb2c0911d0590ec1d0008baa24a56d5634c62d18d464474c714471dd6c645534c6054db646d6c4da465916d0d515615442d762c4d5714594556418d4d68c65d2c494d45251d576158d64747763accd2c0941d4590f4210008b7b7456d15654d55491456c691c54c556965c5d4514356c765515748d704b715458c55254c4d25c5d45554c465b6546b4465a46d455625471765565c6555545c60c53a8ce2c0921d4580ec1d0008b4cd2d4d24574b52516c7565435d46d45d18c5576b0763065715435654d5c5634d454d5449565631476c4916d7056544456d0dc654d964476c4d6d34d4556514b5543b8d12c8931d4580f01e0008b1dfc454d5157646318d4569764655d43546d56506c44b5465c5659657065565764646454b558d414da5496468c704c465c5da471646dc654d54c50c4d635716465c3a4cc2b8911c8560f01d0008aef61760c744c45c65546b454d5748c54d4545634c174946d2c465c4512d51c654d52456a5547545496d4db54d4945685474c545636d55554b456c4c14952d4c658c394ca2b0911d0570e81b0008ac117556554d44c514c558d646c556d5565749544d6551251dac4c760dd12d514749555625d154c156d4658d4b4c4d46519465c651c60d51576d4b45c525546585c53acce2b4911d0570ec1c0008a926d2546d49454c6955a5154b5554d54d056c76d568c554636c465456d4c158452c6d5145c69714ac74246d96dd43164740d74ac7456350c7148c54d346c644c76c3a4cc2bc8f1d4570ec1d0008a63d143156555748d46d54b46460c765558d5550d14d54c5556a55c549514b077748d6518c555548d45543656c4b14d5697549454d555854c74d6d0c4c4b6545654d3a8cd2c0931d8590e81d0008a3538550658d4351d6c65518518d5568d54658d56165c1ac71c4c544545744d55464646251956c75636551ad451d0d46476c750d4769654165c556c6c60c6d85d56d3a4cd2c4941e45b0f8200008a06a18c0776b45c1c65694516144d76549556dd1ac4549451d4a5d616551c65c7546d4c4c5463546c6c4744556474c4dc6a455542d456ddad44c6dd2414d644ac5653a8cd2c4941d4590f01d00089d806d8c45dd14d2d1c6414b770748d519554b4436c657454d44b76c6d0d64706dad51d4254d356545d4db06a5518c4765b1565745446d4c6da45d8444d4ad4754553c0d12d0981d8590ec1d00089a90 else 0x551654d46d61718d655135c74c14544657754d568d461755691415a55548c5246d54d6d55145d5616d458c6a5c46b1246546d56563514d25c58d15491dd4ac6b3b0ce2cc921e4590f41f0008f52c5654c74b534c14d74549074d476c4b71246d54474c74ac52554516d744d554c5454b44c547496556c1c6b141656c635716d516856dd344574d856974d46d434d3b8cf2c8961e05c0f81f0008f23e6114d4dd06b056554d54c714c45c7645a54565d36465615d48d45761196dd1554b18c76dc4c431d62c4d545556d1ad41d6d15654c7541705652d6d1d2545d7063b8d22d4961e05a0f41f0008ef5057474974d1ac4d58556db10d55d451655b656c74c4c58c6b4554474da5c651c45916568d5c555651d760d5b54d14c7546dc15455556556546b46b547446346553d0d52d8961e85c0f01e0008ec5c6d6556c6c74965c76d055154d714c6c1ac4c5651ac644d5154556316174c476c62dd755455455da5494d456054c6554d3646d94d4c65b717650d758506dc57453c8d02d0981ec5a0fc1e0008e96ada551d24156d44c764565115476c4ad4556175d48554c455dd846576c7436d45c658c6474c4975c6c4d44b5705654c46d5746c6dac4d56558d45647625c553163c4d32dc9a1e45b0fc1d0008e679254715658c7165ad452541476d54b65c57453744d5748c61706256c6d51a56c743154345d754c5856d5563746d545152d5465456d4c554c7076c4c5d4625c6343b8d02cc951d85a0ec1c0008e38b45d5458d515654ac1dac6545a54dd4c4434c6d76d1465564596d45354d2c4da56914d755c65c518d65c685c456d145855c65594743454d954d54d6d1d55625d43c4d42d8981e45a0f8200008e09a75556251a5518d416c4dc74444554db4576965148d5d158dd6c625d154c6d185554d645146254db5464645d4dd4c7744c4c4652d51b6dc4d0c641451554b6d543a8ce2c4921d0570e41a0008ddb0d25c5b145656d646471c4345756a54c1631847156d56575564525506556c1d74594d56546dd3656d0d6255474b4655064614658dc5476175c65655549744c4d73bcd02d0951e4570f01f0008dac1154c631545c65555656d8c15ac6c14c746c74b65185c1dd4556476d706d56c4d49154c1749136dd744d145854c748d55476c6114c716465565156585c6d857563b4d12cc951d0560ec1f0008d7d4055496c6d15655634c4b71c4c4748d61552c6dd48d4185d52c6d8d556476d0d505d515494d6d414454dc6c65856554c54954d7556514c6456565c4c52dd5154d3acce2c8941d05a0f01f0008d4e9456548c75474c5b0696555c4d71365c463156549174ac5254c76c18c574965dd6d4314c51774d85c56554c4d254c6535c4c474ad51dd8d6055694dd15748c7643bcd32d0981e05a0f41f0008d1fa718c615565c1dc65ad414dd4d654c707631d565d65251694d54644c1d8d654c565b455c45d6545b168c6c565690645476557646a4646974c14c16c51d74357483b4cf2c0921d4560e81c0008cf0dd516d115562d51c656dc14d74906318c4d4c497456c4c5db4c456db1c654dd14d4c14d1143654d517605555655495b54c4d56345c14d6556555a415760c5d6553b0ce2c8931d45a0f01e0008cc2104c65715846d51658c768c634d554c6555ac6554247165c657474d856b7060ddc061456a5706576345654d51ad458c6556317742555965c16244d525c1d749653a8cf2c4941d0580ec1d0008c937) else (if g < 50 then 0xd54d25d56114c74d054ad56c7146d444654465d3164651954dc625656d4906557706a476856d257425496d6556956c654dd565048554d71545c71574c51685133a8cb2c0941dc580e41c000923ef4d514534d546d56c465549654c6dc554c55495c6c6548d459546465577465456548c652dc54641dd6c4c6c6306556d0c75246551c6254c6da462d554c1ac156d3a4cb2b8911cc560e81d000921068d55176d451d244d518d519174d44b4c7184655657754748d50d4d7554a54b456b465585c45ad706512d4d54c74d1255c6dc1da554c5d5434d5161654944d5853b4cf2cc951d8580ec1b00091e194dc1c756512d744b657485d6519456c555694c654c4a55706d51d6054b54dd4d0d5d5d548c6a5457494569545b6545246c6554569744d742c655558565d769453c4d22d0981e0590f82000091b2804c5565d4dd8c5854c45556545514d25c52c56a5c555435455d485d5474d25c65b1685c6154d56c1db65452504c756545d554365056d8c76174c4507634c4dd23a4cc2c4941d4580ec1c0009183f5c6c54c5d9465565515446dc54c16d54d51563116d446dd465436d5525c554c505d5a5476d4d51c654d51906555a515548c685c755c4ad544d306554c74c71c63b0cd2c4931d4560e81d00091553d19554c6540c4dc525c574c71456555da55156247717658c62474744655ac16d45c6a44c569465c46b4d6549154b6d56594560d71914d5654d85546d4c634d543accf2c0921d45a0e81d0009126885156d0dc554ad47654a455345565365c46d0d458d744651371485d5d42dc154c65ad469644ac555644d47485544add54b46d255474575654d8559077625c4693accd2c0941dc590f01d00090f7d1d054d6d458514a475474594d5d52d4d25d0658dc14d3456d9465746c14dc560d46d8dd10c685c5d4654d1d0c715436d6585d145431574d71ac6510d5745c6453a8d02bc931d8570e81c00090c93496561755654c752465156556364636c46471556d9462d4a551d0d4554dd57456918dd51594d652c71d6d44635656591c548d514d16c658c45c651c6c5756b643bcd12d0971e05a0ec1f000909a46d654465dd85691ad64546518d4574d54644c455b556475d54c4d56543555654465555ad645a512dc56c47495054d54ac55646d18dd4c617474c6d4b647454d73c4d22d0961e45b0fc20000906b34c545656515846558d5154c5651d54c4c762d54454c6d56b446d5748d558c65544c1774245652d57658c194d556d8c6c6d504da44d64634575a51763456d0dd43b0d12d4951dc5a0f020000903c7534d4d24634c47494d4c6dd515d6857615656d5d0d45634dc1da5149654706146da465c46dd542555706c651ad56c645474b4576354465a46155646551d5ad513b8d22c4921e0590ec1e000900d94dc14d94c760c706c768dc14c754574d2c14551b4768d655637154c516c714d555a54d4569746957416d134c61651565594c65b651d4554d594425d451646d4d3b4d12c4941d8560ec1c0008fdec2d465154c5c6d5455574c5b546054d53456c42d54b5497148d456d5b654c4d574d550c64755454a5495d4ad44d2457434d414d656857156a45554dd51748c5d43b0cf2c4951d0580ec1e0008fb005c48c76476c514d055634d544d2d14554d8d55456ad1a46d85c1565d85c65456c1d255c6514c158dc14d4dc6318d65c52555d64755657154d71484605c6d45603a0cc2bc901cc570e41a0008f818 else 0x56514c6db546474c5dc6254dd1476d0c4c574b1c654c652c474d0dc6d94d17645561564625c6a547585765a5c55646dc4d8c51c625d6557144656531c6d4c74c3c4d32d0971e05b0ec1d000952d14db451c655562c4db15763463140d56c617174db4d469555458d655d25c54c4a54a565d50c65d15c6d444d1554565546d4c5ad45634d544465494c4b7048d56d3b0ce2c4911d0560e81d00094fe53554ac4dd4dc4d46d156464454d50dc55455b45749656d515b6c474c654585c53156ad515965c71a51556d8dc555634749716c65a5c5651a5554d74c4554a5d53d0d52e49a1f05d0f41f00094cf135646b1457656557454d65c55d46c4637154d5345d45d9651562c1d644b4616c5745d197160dd5c6d146c4c707651765b4554955d68c6c5654d65194c1c657153ccd32d4951e85a0f01d000949fe6d36c4555d47685514c56524536c761745d156d10d51d6c556ad1d2c4c45565753451756314655d55756c4add06b0641c54d65655585636d658c64564656c5563c8d22d4971e05a0f41d0009470c45b465a555534c74d4c4b50d4dd4d514d4dc654b5169174d6156554355562dc48556c5d16465355456c5741556dc4d5149558d456b654965576c4b18476c4d6d3ccd52dc971e85d0f8200009441985490655770654c5d5485d631d25c56c574306a5c6c4ac65d60dd1c4955565c552565157496d453556d4c56d45ac130646dc536d45c65552d554d76504d6358d3c0d52d8991e85c0fc20000941295155496dd74964652dd46c6b1da5c5464706d45c658d554655165d56c62d55054d51435d2556c4ad5555565714c4740c596dc4d55165d15685dc4651c68519653c0d12c4941d8580f01c00093e39c75c6ac48d41db450644c6375748d56d856d6474d1c45744256b07554965d56558d4d4611762c18c74c163156d25c1ad55442d4d36d454d12dc6d8d55544d60d3b8cf2c4941d45a0f01f00093b4b4c55d6c4d449655655425597156d4c1d4964656304d465d0d647056b4c69654769454d42d158d1ac45d615574c65c6c1c64635156854d5452d4c6dd5156561713a8cc2b8941d4590ec1f00093861c625d514ad552c4657654956c544d56ac558551574d65712d4ddc60d6c64196546561754c742d554c65516356d06c554c52c7476c50c7564474b74554c4b4c653bcd22cc951d8590f01e000935724c614d5745ac6d47540c074d51a46d07658c6350d714d45d45631655c6c4c714c6dc6950d46d54d55560c4d74c769714c456474b7554a54c6d4554d507454b713b4ce2d0961e85a0f01e00093285c6c16d55c76965c5451d2d14c74c750d54256c4d5d2dd465a5515645565ac656c5c655c712c4654742d744c06d4d354756c4d641dadc1749462d55c5246556c53c8d12d0951dc590f01d00092f9354ac51c6c1c4c4c7456d85716c48575525c54d65496514c6c1ad51d36c74971562d45dd1556314c65655456545256574c191c456c51dd765462557656c6456473b8d22d0981e05a0f41e00092ca54c62dc63154d57458c65d7156355255d449155658d6b4c6d56851d54854541534dc4b644d554d56b454556c6518c4d4c65971764156d0c655514d5548c56c6553b0ce2b8901d8560ec1d000929b9465d43556b06545146514c6556314d51b5540d644d47696c651615d42474ac5185760d51491d4c6165544546c71d60dc654d25684745176446d54743654d4434380c42a48b1c0550e01c000926d9)) else (if g < 53 then (if g < 52 then 0x54c45d65ac74c685596c6c654565465c554da556d3460549654c654c4ad5c756054b6564644d712c6595454551d625d64753156d354549065565c46c495574553accd2bc921cc580e81e000981ca5245542dd6542d511525c5d5434c658ddd51c6a516c54646adc54965491a5c74754d6171244ac74461560d74571da5d457658d555656c556956550637644db443b8d22d4971e45d0f81d00097edc46c14d5b445dd1d2d5474945154d4db45717658dd5c657474591c6c48d5184574155761547646347634c1c4b657654477554c7496c52d568c7064558c5d543163c0d22d0911d8590ec1c00097bec571ad55556c7456246c46565d945696dc6c14d55add45946545125c75c4555c4c714c657574345c6adc165ac55c625d54c695c65c16a515a5447544476c5554b3ccd32d0951e45a0e81d000978f97156c56b456d0d4574d546176c6c496dd12dc18c1d2545d4d50c4d55436c51d656d076c74dc56534c1a54d56d16c6545594d6517556851c4315637654dd4d56d3d8d72dc9b1f45d0fc2200097603554525d06b07496c658dc5476b07417176552c6dc165c654d504db16a5d4d345c544596d14d5c1ac774847744d8c6414d15c6c6c63565c65436c18d12dc1d5613b4d12cc941d4580f01c000973166d4555255562555d49564544c56554c646d1b4c716c4c546470635656c476d254594d5574b1494c6c748d5356546155656c646c714c556c549554d25c74a47753b4ce2cc961e05b0f41f00097029548dc5465c6c6c62518d65c54d355548c76d0c49552c474d655446551754d74d5755774855148d45add690658d5525d555ad455856c4514da5c45c496c6455d43bcd22d4971e05a0e81d00096d3ad74565c4c14954c6c76c1565a5c715654b1c56056965c5a5552dd644c4551768d5c4c1d14d54d5254c54d7558d74256c653515656944d5176c658dc65156ac753c8d52d4981ec5d0f82000096a482c6a4742d4574c74d543456d65c6554d4d31485d4716d5a555154ad71c485d6154c4adc74d58c6c4c1c695056d76c4d54457476d54c651585c6b5714857616d53c8d52d4971e85c0f420000967568d45c515c75605c5954c65c451b065d5d54d495644c707654d51c654c55a456565c18d06d12d51c6c7434465c655c4dd174d31494768c5154b56545555634c653a8cd2c0921d4590e81e0009646c94dc4451db076b5654c4654b474c6515246d45ad555854d5ad5543074d246dd4c5d6c4d9644b44c14d0dc71d564651a565d4646d4944ad55056dd6474654562d3b8cf2cc951dc5a0f01e0009617ec55a5514c76465b6dc6055558c6a5d45691d4d25c55685d1dd45554745d14165456d69557742571da554658d45d05c65b516c4d544d4c4b565d4756246d5456a3d0d52dc991ec5a0f41f00095e8a4557695184646b745655564556556d4654450dc74d1d8d46c56d060d63745544d56155635715654857460dd55d2c6416d65444db4d5625c125c5652554c5a5573b4d02c4941e05a0f01e00095b9d4c743765064176595685c74d474d0d49476165c1adc658c605c744615dd4c6c55d4545ac54dc65ac75c605d5431458d6594425dc49715656c7496c4c756a57063b8d12cc951e0590f01f000958af51d645706571c6d1a5c15685d547658475ac456dc1d645656374c4576354c6c71d244c56255646d245654da540c75525574a57546304c5d4d74b46c4d65146543b4cf2c8921c8570ec1e000955c2 else 0x46d7647691ac6d5495c6c651db446dc4c1da54c514d556c50d57455568d6d5c5d6c575245646d152d5074c46555d655744dc554365c70765c6d446d54d652d563e4d92e89c1f05e0f8200009b0a655c4b18d55451d6455d42d55d34c174d646c6255651d4b15436c1b14d74d4b156354454d54471742d5174d35416555631c696c74d654d718c743154c4354d5443b0cf2bc921d0590e81b0009adbad34d57653585c5565a46d50655476556d514dd4b5569744654555755694c456d55c6056c497174d62545ad545752545b4c6d8d51d16c65c6a55c45c775d4846b3e4d82e89a1ec5d0fc200009aac14d54c5614655474d254c616565685c6c6116956c6155d4d445c5c4d645d548515696c5456374d46d4585512d4dd4c4918d51c65551ad51c4c5560c751565c6d43a0cb2bc921d8560ec1e0009a7d955ad4c42d5594d74a5658462c5474351d655646b145c6dc74d4a55d647558d5c14a5196c4d25c45ac525d545d54d62555557434d6914976456465510d65165543b8cf2d0931cc580e41b0009a4ebd46517424755456d518557476ac45568d550d14d565516d515625c60555b4c4d0d544655a554d54c50d5474965685d55431c748c636c616d52515647558d414d3a4cb2b88f1cc570e41c0009a202a5555695c5625d55460d695585514d555568c5434c654c45c6564474c655d525076d571d4b44d4d64565516d557451254d246c7453156a5647545b6557614d643b8ce2c8971e4590f01f00099f146d4a55474d54c750c5496560c1d7658dd4c485c655da5154557655244b5745d1ac06d94d4dd74744740c752d45c644d704c6475b15760c651dad45b5476c65443c0d22d0971e0590ec1f00099c246312c74d4560d1d25762576c4b6544c65765a4654d5435a54d25c1548d43750d4d545c4d659655c6c4c655554d1425c716c554c1d65d14d0551654dc4d2c4dd43b0d02c4921d8570e81e000999385506dd2c65c6506d2d6d46c50d554d6d85136c6d5124646d95a54d54d6585654c5dc6d4568d54754d8c74745d116c714d457454c154db50654c7174b5744576c3ccd52d4991ec5b0f420000996454c60c74d5154d6444b656d0d196547631563145c4d44c5558dd5564763556c4c646d5563514d0d5c4745b50c4c4c637706c6d1c45c46a5c557625d63464644c53a8cf2c0951d4570e41d0009935b344d6dc71456c4b46d8d5545431c4d559654d5554b5706c46d85c555691654c7154a55574952474549654db4d4625c4345174dadc51d61656c14974c174c651d3b8d02c8941d4590f01d0009906d25c074d1d525546d4585196555c56255d16d57456c60d71568c07542d1adc7461556d4c558c1adc654c544d515634d647514d768d19145634d46d6514d5465d53b4d02d0941dc590f41f00098d8095644ac64645d4546565a5c55765416dc1a54c5d85d70745854c65446b5c4da5d1d247545d51c634d18545b4c6546db565548d46944d4c6565b655c15b6565473c0d52d4971e85c0f42100098a9043474965c5b4c740c56c71d4d4c6d546dc554554471a4554c7516d455745ac4d1565468dd1976d45c748571c6463565446dac1a5c714d714d364656b750655603c0d42d0981e0590f01e000987a0ddc18465446d176d458c556d25d44d462d45449714d74d158c60545d145585696c65436d44556d6476c651b704c5c6c547625d5469465c4a577146556551c5613accc2bc921e05a0ec1e000984b5) else (if g < 54 then 0x46d4475da55565654c5635c7495425c458d65565915455436c4d4c561546c6c5552dc64546546dd4d3148dd1c6448dd1d548c4576565856c0745958d550651653a8ca2b8911d0560e41b0009dfab594760c74dd42c6d41714c63174d9707456c496c7154518d45d456c556d455634d6b064657154d45ad544965d4d6c544d75585d44d0dd1c656c455752c646d543c0d12d0981e45c0f81e0009dcbb96c4ad4197156d8c646165c4c4d46549654c634d568d474da54955445506d4d5145ac50d6dc4918c655446554659556c65946b6551d456c5474a510d5316554c398c82b48e1c8570e81b0009d9d553646dc554594c740d658d4b4d658dd4456d434d511651565774d06565d0d74554c6414d8558d56da54476c74c465d246c616dd14c63174374456d512d5755ac3c4d32d0981e05b0f8200009d6e46c56254951c76b54c5645565b546512dc1a54d558c6545516d914c56c75554c6954654c56344d5d5c56a5556c5634d51c6555915658c615a476d650c4c6524693b4cf2c4951d8580e41c0009d3f76d1565856d165125d5465d256dd455356c45ad41c4da4657646c74c14b77144715748d6176d5565454551c6c65c6b54655651d2c4965d1dc636c748d55714b463d4d82dc991ec5c0f81f0009d10246d54db56554596c16d4746d4dc4b52c6525c55b646d165c55d54b443746556555644dd19456d14c6d9645d65dd12444576b556547446d4d0c6c74ac434446553ccd32d0951d8590ec1a0009ce0f5760d742d1b4c125c7545454d655474d44d52c57496c4d65d916c5536c4dd1562dd5450d1947494c47658c6545a514d965476d416da45456d345d5c65c6549063bcd22cc951d4590f01e0009cb20dc4d8c4ad554c551464646d4c576c1d6576585694c634d514b15763565a5c52dc55ad12d542555d5496556db4c6545c58c45d74b554c634d4706d1d6546455563d0d62e09a1e85b0f01d0009c82c8c14247425c75574da44c74462d1c4d7656857496544d5c4ac48d136d525d4634d45964565ac5585634c695717434d0656d704c6d5c14171774d85c44585c1db3a8cf2c4941d8590f01f0009c5420765854b4d654b6d494514c75565d4d185d4c6555c696d4c6354355745c52dc7154d495646558c45774945c1694d650c574d44d7454749574d140d7445a46c633b8cf2c8931cc580ec1b0009c2544d4d6453177691ad4c654c6549646dd5465457497716255691d6565556c756c4ac45d34c4c565d054346356d45a476d165c654c6d5463646d56c4955d45691633d0d42d8981e05b0f41f0009bf606c762c634c654dc54d36c654dd2542d5710d6574574634d65560d5456d54c1556548c5706b6c54c6c7754d54c4d69715631545ac634542574c4c5dac4d2dc4d73d0d52d8971e85d0f0200009bc6c414625dd456dd425c758c765b156150c65496551dd54c56475c4a549474525565506a56d54d5c5568d714c6304c7456d0dd45655074c56ac6b4c56c5c644c54a3b0cf2c4931d8570e81d0009b980c55dac4d74b0631565d51d05c52c1561765175616dc71655244c658c754749451b54d4dd1346d45d14d657134d456d44974c685595d4c156db148d465d4d056c3c0d12d4941e4590f01e0009b69076d51c7425518dc546d4c5497546a46d06d45dd6540d555251c4d6471d4575568d5555768549654d4d47554345d515556354525d558c4d653744542d56d554453c4d22d0971e0590ec1d0009b39f else 0xc65456551d8c4ac16d5965c651c4856d7514c1d6564655764556571562c6d654475c6d0c654d1656d5615714465c554b754c65554d976c6449554d452c5d496d3c8d62dc981e85c0f81e000a0e784d518c76856585d1c568c12dd55465c6c18c5d8c65c4dd254d474d45c6574645465c4431774b15496416c4dd5dc6454655c4d4c55560dc631645650c65da5d553b4d02c8941d85a0f01e000a0b8b65b1c6d554c46917756856c534c44b6c6516576319174c65574d654d054c45c158c651576d654945552d496d1d856c45c6545556d3156944c5c4ac68ddd55d853c4d22d0961e85c0f821000a089a4549454d5ad5174354d445c56d4d0d5c442dd559654c64646dd554d5634510d5556d465597446d4ac52455c4c4d8c65655d46d4a55c714c5d5434d4b552c15653b8d12cc971e0590f41e000a05acd154b65c6b5556554c654d0dc55855c56d48475162d5554c718d55c6c6c745c1b5568dc4c6556d54c4d5615554d450d54754b74c496c5745d8d6450c576a55463d0d32d8991e85a0f41e000a02b8576b04c6555c485c5d5446d555436554d746156d68c56d55ac6854a55185d552554776474614d54b555454d764654c65496d45b4c748d706db4c431c4dc645463c0d32d4941e0590ec1d0009ffc8176554c4d74305636d456b4646c7446b1762c55115625c6c4d156569556c76c64712dc51556d4585c6d540c1596c56474d34d451754971d748c7546dc554d7493c4d42d4991e45c0fc1f0009fcd744d4c557156c6ad5194c64655631496554c54d59542dc4b156d647544da5555456c474c554d5c5563714c65c62c56d4565c546c715654906d91651ad65c605173b4ce2cc961dc580e81e0009f9ea4d1655465746557060c74d431d4d4c456d52c52c4d47465c474dc4d6455568d456c6575316c48d5635064556d56463716d2549454365c55d654c634c754451953acce2c8941d8570e81c0009f6ff544646556d65435c4c585744c4d7174554d5454955a46d10d7154d46b4dc1447056b4c65ad414d94d7074d17156a515549645c634c6504d44da465c60d48d554394c82ac901c4550d81c0009f41ad345d18c6d46a5d7437169474d254d05c714b16d45659707454c550c656c56c625c5d6c569554144d19656d45560519744d74c6251d24646d4c55742554749563acca2b88f1cc570e41e0009f12fb506548dd46dac4d8d46474944b54d25554c4da46d430748c4774319542dc5545854c6d5475685d645d2556a5764652555485536d740d70743542557634c55433a8cb2bc941dc580e81c0009ee454d6465c52dc6c646b50657534c647691c65c45496d4c74d0656165d4518c4dd655516d0568c751560dc656b1548c6364544ad5616448c7564745d546254d25473a4cb2b4901c8550e41d0009eb5c54ac654d25c585c6545154dc4946d94d4646548dd546955647458c6b4d655554c4d1ac4557696d446d40d5525d57156444dd8465745556544c74db4c56c7154c3b4d02cc961e05a0f01f0009e86f496556c61546a44c694dd5176dc16d051b6c6c6d9514c55549645d8dc6446c4d51654db1494507496d5d445b462ddc645741474c16554d65376d06d51b0748573b8d32cc941dc5c0f01f0009e581154251974dc57431c646ad5c71c656c4614c1637654d5b4554d515434c4635d48544776d54c6176c17630625c741565c65c569714dc4d5251947494dc7160c763b0d02c4931dc580f01d0009e295))) else (if g < 59 then (if g < 57 then (if g < 56 then 0x8576054d65d645c635074b514d556568c7174b50d54c62571d0d445c54d8c54d2542c74c6d55614636d51d2543654d4548d16355574540d715657154c654c12d3a4cb2b88f1cc570e41c000a3d545154c657554857448c745d4c65634756d15625d1b14c7542556513465c5d8d54c5556165437645c74b5560c64746a456d4c065ac5165455656c555685546d4d53b0d02c4941d8570ec1f000a3a6845b156c6c5155625d55495d4c74c4c194775484714c74d6455c68ddc554dd4d465c5c4c7148555ac45c6156dc1d4c515646c55ad552c65496d446d45245d634c3b8d12cc961d4580ec1d000a377a54d4d34c65d655451906d56154d1548ddc644b75076d654d453076c55742455a571455464546515656c5256d54c6db4514c6d1656574d14d474d06d7552465453b4ce2cc921d85b0ec1d000a348d34dc4dd45718d56c6314654c6d45d48dd156d125554a55560dc7056a57431d254c4556544da54d65c5d46a570654d456c55d65431568d7056344dd84657485c13b4cd2c0921d4580e81c000a31a0d4c65553554d9704c7562c6975c6c169770647145b6455654d4355650c6575468d57616c52d551d0555762c7556585454d34c555634c6165558d06a5d74d07493c4d32cc951e05a0ec1e000a2eaf585d658c554c5468c1ad5568571d654657544c6c4da54c65156175a5d54d2c4d742c454d2446c716c7615d8444d46565d0d717456d61154d65514d59644d64143a8ce2bc911c8570e81b000a2bc5a5554b74c546571d46c505d716c1d74554d346a554c655631454d5514d62d5454d96d545d48dd5718c764611ac45d50d56465356c74c5164474d54d655560d453c0d02c8941e0570ec1e000a28d56114c654d525c5dc74d0635554c063645dc4a5d548c16314d34d6516418d6c49474c6344c714dac556414534d554c74c691491636d5745ad445744554b7455c6398c92b8921d4580f01d000a25ef0c4c534c7565485745654d6d94d1c7414458d58dd56c4549654c065dc4ac5655758c65c457565144c53454c7554d48d545da469714d455696d540d5057644b463a4cd2bc921d4580e81c000a2306555706a44d254536dc4d2dc47646d1b74554c156504c63546b1685d456d1c65425d5575659644c6d4634d5d1a5446db714c657455704d6544da5c715659149543b8d22c0971e4590e41d000a2018c754d4496dd45145d4c5658d5556c1d644c1d5654b125c6d455c6dac06545d6da55465c554c65c645d856d5065257154d516c1c56d4d85c656d74157435541563c4d32cc961dc5a0f41e000a1d27476c55654dc1ad45496516d857454d458c6476317644c5431da5d555652d57614c4d742547056b18d716c4a5c15763134554d4d706d255574b060d475944c1d73b8cf2c8961d45a0ec1c000a1a394b651c6b4c5651c65617145c4d2d456dc74d519644c6d965652dc554c71d564546c754d654656d94c6c169555645494d4970646dc558ddc5434c4dc76c54b7453d0d62e0991e85b0f81f000a174554d4d5634c4d4534c456d75d54c4650d55d2d4654374c65154d4c71645b4554b46254d55476845ad05748d45d4c5464646554748d506536d65a46dc6d65558c43b0cf2c0921d0570f01f000a1459d5244b56456545654b4c49558d569715748c6d446174d4d74b5149574d306da5c52dc70765ac45c54549174d244c45c5d94c5745d6514d4dc544d714dd456b503bcd22d0951dc580f81e000a116a else 0x45c457646dda4651d65dd513174c56414b454c6d14c75424655251d65514d1b47562d575554c4652c76c156d855154c6ddc548c554b6554d4d55636c45c185c53bcd12c8971e85b0f41d000a6c0054c6b4c74b155450696559165555565555ac4655644d474a452c6474c6d1255455a50565c5857706246549754c696d55d58c6d45654c1d4651c65d4c494d4da43a4cd2b8911d8590ec1d000a69176d555456c56b4540dd4d854d54c5d4b515740d6549714c4c574304c46d0d655d16c1dad54d165554c764558dd454658dd19454c554d05c65ad45c443554255653acce2b4921d4570e01c000a662c6525158516c696c6d4c7076d8d54c5545534c51444776254c5463065494d1774d454c550c5a44c764715634c174d6350d44d58c52d4576c6550d550c4974654d394c92a88f1cc570ec1c000a6347458dd1453185575646c7140d56d158545762d5454b4485c455855146b5448d6d34c6a54d950c45d6456555548dd4255556146d251646d85654c715454dc55743394c82b4911d0570e81e000a6062544d6165631568558dc156c5755605c55762554740d65116d06474c5a5dd49654916576145654c15ad45574947496517694d55c64652d5074946dac647714d253accf2c4951d85b0f01e000a5d774a554562514c54c65754a5d5515654dd4558d554474856d571c655d461651745c5254d94d715635c65c1d6c6554b158d454c6c4c6d856976505644c75d254c4d3b8d42cc961e0590e81c000a5a89d465c6d745d6b584754d0d62d5654525475456d5254ac51c694d476c631585c651d655ac4dd1d454c1c68d41ac54d6176554354769654c6955625760551856d53c4d02c8951dc580ec1d000a5798595456c4d4c56d540c625555554ac7456b516c4d6251d5a565c5c4d545b6c6444d5451254dc1add6c4c56516d5554355448d51c765974768d504c6d55314d5583b8d02d0951dc590ec1d000a54aaddc75557424196c4c1a5554db6c4d14d6154b7065744c654654c59176b4c154b6546555354c4254d65c7697546549555654b074551c769718d646c57436554543bcd02c4951dc5b0ec1d000a51bb543744c54d625c658dd1c6470655456b5574a5452dc654c5576247454174c4650745ac65c71ac714c65a51d48d474d8c5854c749465565d4652465d52550656039cca2b08e1c8550dc1a000a4ed4c5dd7425518dd1c74944a54951d74d356568c64646d061651d654d54c5454c652d50653547485c5495d4c6d1d5646d437184574345c5ad44455654c7056b4d483a4c82ac901cc580e01c000a4beb556b4465d550c6d4c46c61550d56c6d5431b6c4c145c55ac6dc48d69714624696555244c695565d60d476c4246c63544d1d354d54c474d14c1d4c585d55c4a5c3a4cb2b4911d0560f01e000a4902065554577455854ac4c4b7056d8c454b554247156546544d65b6476b1d460c65d4616d45545549646d5562d46460d7556d452dd454456534634d45ad458d51473a4cd2c0951d85a0ec1e000a46196b6449765460d5634c4561656d057456c5dd0d4b655525c554542d51c4c4d5c64556469716c647154d464715ad54b56446554d1655554568471655596d5458c53accd2c4911d4580e81e000a432e6c4769714345d5051d8c6965c54646a54d94d65544c4d7076b16c744707625d51d46d54d6b162d54d645706556c4a5c12dc545d5d545ad47074c6c1b657615463c4d42dc991e85b0f81d000a403d) else (if g < 58 then 0xd136c6d5d4c455c6d5176d245647474b460c55556b546a546dc4d9651560c4c6d5185c1b16d654d749705657162455614d65c654c1c4c716c6114d46452dc7153b4cd2b4911d0540e41c000a9a8554c44b1685576540c56d4317634c451d4dd554c651d05dd135254c657748c5546b4d4914d345065d474d434c760c45ac4d4c4dc55760d18d51965c554b4d4d253a4cf2c4921d4580f01e000a979cc154dd452d546d96c1ad455251d4854565c717434d654c65d605434d746b0774c505c5d44536565d2548c7494dc71565c4c4d5d44605c52d65c48d75c568d54c3b4ce2cc941d8580ec1f000a94af6158c517654dc546d45531c654dc1da54d1651d456456d4d2c4da5d074446dd645246d5634d568c651dd6d05c4d46b065454b12dc7542d51d65c5304c65456853b0cf2c0921d0570e41c000a91c3c5d165c1d4c45585474b06554c50d54a474c658d54d6454691c4ad474914556c6d5415616c6a51c563156d510c56452569465d256d25d1c49154c6d4c54d516c390c72b08f1cc560ec1d000a8edf654554d51544c655176254c534c744c65dc48d46c5562c554d2d496dc505d554d54c435549156b4d51a4654585c456c1d7425d45552c4d254c6dc4c52d544530394c92b48f1c4530e41b000a8bfa6c65d558d462c704d71645d8d514d154d514534c574d05d51644646d31d6565074456b446dd0d4d2456454c7540d65d4c4d55465452d770645256d54596465c53a4cc2b8901d4570ec1d000a891144c75944d6563546c4d5194d491556d45554760c656b44d655254d431474c7185d4c45db4c48516556d6a4696545624154555d545445652c565c454c654d594c394c82ac8d1c8550e41d000a862c476256944c4dd4c641c454d4694dd1c6515d6555c456c46c156345611d25c5d417542c654dc4c52d55a54c4c4c1d4b654719176b45049716c646471763707485398c92b48f1cc560e41d000a8346c1946dc651918c4c6344474dd1d25542d556594d4c6465d4c50c6d5146354d54c52548c5156c4d34c617464755c4a56d614d646535c625c44dc715c60ddc46d53a0cd2c4921d85b0f020000a805e49065d256c15416d17431d44add4d434c1c565d706d07563556254c74c696c5155644b65c14d8c625c4d8c65c706dd0c6d4d43584465056d8c4c5625496c6dc539ccc2bc901cc570e41d000a7d776b04c65946474d55576a44d64706d457646054d514474d658dc56355d4c6460d55c6d543744d4d62545554c4d70641c651da44c544d56547494c6c62d54455653a0cb2b0911cc540e41c000a7a8fd61645054dd6d16c4742d74c742471a4644c658d658c16d551c6c5554dc6d7156114d5746418c50d4c6565504b5449142dc554d706d2546b07634c6c497148c438cc52a48c1b0520e41a000a77ac65c5635457654d7646456549457454c75906d6c4556944d545251b06d516db45d71c6585634d557425c4652c6344748c1916846565ac4965755743765706d68d3b8cd2c4941dc570f422000a74be54554c425556312c65c50dd54d056d512554c655654c4db06574558c64742d19454c7645545654463556247654446b4d12d17548c747494d558d54555d054d4338cc92ac8f1c8570e81d000a71db1656310d6448556c654c6b14575476d1646b55456d05d748d516c645658c64474d94650c65d74c57494569651dc6d136c156c655706d6545459065d7136d168c3b0d22cc951e0590ec1d000a6eef else 0x4dd44558d655474c696471ad54c5c56b4565c455b704c6551658d557694c585c55c6a55154d54565616d4d631562dd512c44c565b44c4dd1c65584646585c5563b8d02c0931d4570e01c000ac932d1654584550d46555a46c755434dc1b6444c630765d2518c650763454d496547454d85d54d44c63584616d51435425d456c516c4d542d5d54944554d64614c56384c629c8d1c0530e41a000ac651c7545c4c5d24445dd184656a476d158c62c56d4d355644c4d50637074965d7049554adc17647655646d4616c65454c6525c465696d518c16d644c4d4c71dc5633acce2c4941dc570ec1f000ac36606c65c6465b4d44b44d546d546d55d8551d4d54654b165c51457140d646c6d4565b4458d54964654515b4c658c754da54c654b454b7545646d15434c6b4c71573b0cf2c0921dc5b0f01f000ac07a4c655154ad4251d42dd459456d42d7624751ac75614d546542554768555c4d5514c55b46c4d55514d55494c1ad5469654d245714a5c59554c646551765c4a56d3a8cf2c0921d4590ec1f000abd9045ac75145415d7646b4554d5417174256543455146ad494c1d56c65545694c485769655748554d654dd58c44c1d456555d46a5176c16956d514641ac6d56b4c53acce2c4961e85a0f41d000abaa5a545611d5654c5624553646d54d5655124169557656954485d4ad7135564714605d6d4c5c56354c4c545562544c706c76c074b74465654635c451dc4c58d4ddc3a4cd2bc941d4580f01f000ab7bc6954c4d5254625495d8c6555469465c65744b54454c7156d2d45446b6d45c62d5554d91774c655718c4d2555c6d646d96556a565d64704c646c6d15455716c653c0d52dc991ec5b0f01e000ab4cc4555c62c4c76970646dc4dad5d645d85d54556c52c4c65697546d6dc1da557454c641d05c5c48d6c57142d56c54d254ac7744c156596555651a46d4db04c56d73d0d72d8981d85b0f81f000ab1d81d05d55c6916c54c4d8d6545d497646a46c556d5452c7554c762c6d54c74548c6318d564656d54c625c716a5515605c12546465c6d8c45c1ad544d0c65d154c63a4cc2b48f1c4530e01d000aaeefd1354c6565454d6356514365564645355548c6596d568c4c6d16d5695462d5644c6344d5c536c52c4db4d15447694644d56b064647496dc165c4459554c65d153a8cc2c0931d0570ec1d000aac05c74d636c68d1c574554431c68dc6d6c64544d8c74c62d54d4906b15455716574952d65510d65c65c45c44d695b4d44c55d6254636d46b165494745adc55245a43b4cd2bc921d8580ec1c000aa9186d513754c156c54d758546554543585d45c645631656dc445d2d44650c1d61574b71465d4d8c76c55576c1548c634dc4d7061565d4d44b65c52554551694c1a53b0cd2c0941dc570e81b000aa62c4556b50545c54c651d0dc74365c12dc54562d7430615a5d454c4c5d345d4d5254da44c5585c4496c16c4c55d490769750d656558d515495565c45dd1a444596d3a0cc2b8921d0590ec1e000aa344145d16c545656d46d154c5b06d54a555694d46d54b4c4659465c55246dc16585d1c569654c5461564185c56a57514c71ad074d254446d4d7456855154c514b46398c92ac8d1c4540e01a000aa05e504d25576c546d51c4854d548c62d757074c7546510dd5463516c44d75694d644c6d69552d5446d4db065454476c558c5574a55945c15436d56251c74da547163b0cf2c4951dc590f01f000a9d72)) else (if g < 61 then (if g < 60 then 0xd515774b4c71630657156c6c6d54374c45d6b585454dd5451d56c65c4d8d718c4d4d65d71d8d156506c5545c17634dc54b4644c156d5a54c49655d0dc5d424653d0d52d4961dc560e41d000af7c75654d76d4594436c4594514da5d745d64750656d257655634554d154d56d25c46d491765d16c6591434c554d712d57465455a5554b647544d5476d346dc1d4d63d8d72e0991f05d0fc22000af4d145c74954c64695a54d58574d5164656b65c715655714d46ad1545255d6054554ad550d74c7460d5c5304d749556d51774d25518c56d06dc496d471c625445a563b8d12c8931e0590e41d000af1e3c71576c745568d45c49556556dc55146570768d707654465c52d4d5655c4971484742dc1d6d45c6a47156dd7446d43746947496556556354c6d514d4c455d7403ccd32d4971e45b0ec1d000aeef0c755c4c075636c6d45d44d4765c546b1a5c456c655460c7656c4434d56c46d16514d656355c655655d468c4d5d2d4d5c4d8c514c6d46a565a5452dc65d2565573d0d42d8991f05d0f420000aebfc4651569547655146b5c4d6d514c555431456c746254716d1454556d448c754c5745ad50d556d431556554965452d4d8551548c06d516555576244d555316455639ccb2b0901d0550e01d000ae9155314c6dc4646575461156b1c61656304dd85458c634d65457645637565654461546d416dc1d4c55246d5465495246c6546d5445d474d46d12dd65c6525c60c1339cca2c0921d0570ec1d000ae62e6d554d25d5d48d5565446560c710c1d5636c75c6554657565d246318556554d4154ac55d430651a5d70625465b454947694d6d56956c61448c654d5485c5465d3acca2c08f1cc580ec1d000ae3434314565d474945165154b51565a44654c4c4d5a465d4c12557176306c6515655074d14354761445145b16d244c456c4b55054d314745554d650d5645d4565194374c229c8b1b4540e01c000ae066745515634c425545d65143754914544755425c6345636c496c655906254d0dc46554615465ac42474748d54545d345658d55854542dc1945c556c4c185748dd1378c329c8b1c0550e01d000add88c740d554631d6d4c6dc4954645c748c52dc44db4634c45c6254d45b5a551b54456d45965c5568d414d25c50dc634c546556c44555dc6545c145525c585c54d0c39cc92b08f1c8540e01a000adaa1636554c5d8d460c1d4dd6d2557454655c62c49654d94c1456d41c4dd550c656525c5317651c4d65714c7144706c56464456d63185d5461706d8543056d84536d39ccb2a88f1c4520e41d000ad7ba450c5546564645634c5655065316255d16c065c6b546545d5144c4d745654b5461657625c55c4b44c7546d85c1762c49654c6d5554c63546c1d60d46ad04d165390ca2b8911d4580e81c000ad4d6474c4c4b550d554514c565d58c1625476d0c5714d645462d44651c65d4c54d44976c634c4c4c6b156c4c654d556164611562d655695574d54569454b4454d74d39ccb2bc921dc590f41d000ad1ef06dd4742c4437546a474536dd51549714c644d65b1d4854549714565d644d558558d4d25555691425547491314ad55454d2d16558d5057694dc659454546556339ccb2b0901cc570ec1d000acf08196546ad54c425696d4631c76b454d2d45051da54546c65645a51c56b1244d74c5456d85065d55d0c48d55b15562d1c625546dc4d965c5054d6c4971465d46253a0cc2b0911d4580e81d000acc20 else 0x8c431b4dc7056114c5c6da5c652551ac4dc5db646c655554c74d4c652d148c636c56176c56944dad51c6c1d74365c7165c76358551c60dc7496c54c50568dc4c3bcd52d8961e4590e81b000b26d8611763074da4755651d54a47556d0c55616549074b4dc704c644d71c6dd515458c636555dd4c46470625556c6506d945c5556b15ac4d62555556c1d314c657433b4cf2c4961dc580f41e000b23eb4447695546574b745584658d57546b6d446355458d74ac4d4c6165625555c56dc55251c6c765546d551565ac654654d536c4d96555c48c65636514d55b46c5613c8d42d0971e45a0f01e000b20f965458dd57468c74964652dc5c6465d2c145c14d34c74c754571765b4d5474d2d4d15ac4d5525176584646d51c4b54656465a55c554562dc76c4dc651461746553c4d22d0981d8580f01d000b1e086dc463552d56a46c5304d6474dc4631d0c65d5563146d45625d5460d55c6114d45d2456d45c6506257704c6dd62546d5654d47434c6c4d454c6b4d646dd1c6543b0cd2c0931dc5c0f01f000b1b1cc44d6525c7546561476d435946468d55654d7456554760dd0563168d5574b1c651c6518d55644d1657456b596d562d4dc56244d56554c536c06d446345654b443b4d02c8921d4590dc1a000b182fd5174c42574d0d456b4d4562c75c6254565516544558d54945c56851c6dc652475c4c55d4d85494d544851d654c485c7561554d70646555d56506d251945c75d3a4cc2b8921d8570f01e000b1546a5c4574654c4b70655654d4251dc4d6d452dc15d46d6c14c4dadd1d11760c1ad54d06517557454354b4576d14d94d54944d0d7452dc5554b50c65706ad6d45653c0d32d0971e05b0f01e000b1256554d5315742d0749464555d646c6555451b6d561576c65434d5c61176d8c634c53646576551436c514ac6d85755651d0dd51c74d2514d46c61561565546525d13b8d12d0941d8580ec1c000b0f68c556a55536d44d635615636d5465d45764154306d354d45d6dc52d4d534d45d40d4563754dc6d543154ac076c1548dc7758c45ad516545d55644652c74d55c653d0d42d0981e0590f41e000b0c744d55474d548d555b54d514d34485d5454d34c651c65647176536d18dd746c1c7416554c715256576c756454641ac62d556545c4d0c76254756c17563645615473c0d02d0961d4580ec1e000b098476574d7654c154c745625d6d0d51476851b14525d546c50c4c7696d5c1c742c465b6d185dc5543456da54c45b52c4d654d4546556d6346d54756d5544c4c75543c8d12d0991ec5c0f41e000b0692d56d2dc54c474944b5474d65c52c75556594d1c65c57554ad568c556c5a46dc6c71565c4b55655165d0d4c6dc65552d4d56d435d2d4445c6318dd713074576b43e8dc2ec9c1f05d0f81f000b0398c5d4c56975ac4d2545452dc6c4c555436c4d4db5416551b1545556d54d4c6dd74d548c5585c1ad4556d4475dd42d57565446d5854d2d1306475d47685d65d1d23d8d62e89c1e85e0f021000b00a2556d85634d548c55ad56c5574b14ad55524176518465a555474d5656d1d6455749654b06554d4646d6555605c765434c6d1465c5356c6d54d714d516c685552c3c4d32c8971d85b0f41e000afdb14d54d14d658c6d4c4dc5468dd14255494776551d65554d3655c565ac550d475456c4d4c755658dd546d51654c754634c63456d4d9556576c51474b06371657743d8d82f09b1f45c0fc1e000afabb) else (if g < 62 then 0x65d75554ad54c4c7474a47452d506356474553168c5485d76c1d655157616c575456d54622489224891e05a0f820000b29c7 else 0x0))))))
def fword (i : ℕ) : ℕ := (fData (i/16) >>> (624*(i%16))) &&& ((1 <<< 624)-1)
def lData (g : ℕ) : ℕ := (if g < 3 then (if g < 1 then 0xa8a58d88a9188a98e9a8a92db8caadb18e9825aa8a2cac48d8a2298c2daabaa9a84aea8928aec4aa3a98ec8c289589a8db80cab8c8a58290bbaa3ac0ad2290b8380c72988c1b8520dc1d00002afcba8cb18c58eb8958b8cae91ae218e818a8ec4828acb0aaa8d8baad88e92d8a983a98e968aa9aa898e282ba98e8ac6ad28a21a8eaad8ca918a2ad2ada318cb8d0398c82b0921cc560e01d00002816a9a0bbaa0da8b0a298e9aca318e0adaa98c8e292eaa8698b29886d8c48a8c8d8a6a9a0b8e8aaad08e8a869ad89b4aa0ca68c4baab1a83588e98c6ed8a188b588388c62a08b1c8560e41d00002534c8da2698c8ec698a69aaec68a0ca0d8cba2aad0a38ca368b88b18ecab4aac8ac28eca482d8d8ac48ac8c6e30acaa8aa9a6daa980eda0a94aa8a3b188da8cb48e394c82b08e1c4570e81d0000224fbac1a918caad0aaca8aad8c4aa28b6c8aa84a9aa8ac8a8db20c1b8ca3a9b1834b825b8886b0ae8c8ba9aa2a96a1ae09898abb1baaa688e858c48b6ca2928a2c8380c329c8a1c0550e01900001f6fe38ad8caaaa82dada1b8eb08c88ecaaacaaa2c18ba2ca9890aa8ed8989a4a90b82a96898c8ed898d0baa2288cba0c8e0c5b8cab0ab89aa858c68baa9228ba4ba38cc32988a1bc530ec1d00001c8ca48ba8aa2ad0ba98caea3580e98c6a8d896c898cb698318d298e29a1a98da1828aaab88a3a5aa0c5aae298ac63a86888e9aaa8c5b88cb4aa688cb58e8ae9298938cc72a48d1cc570f01d000019a988b58982aca9634b8a2a9ae81828b88c69aca68a2a94b884b8ab2aa9ac8bb0b8a86aa8b89a292da92ed898a9b48928a9ac4ba8a8e81aa688e948e0ca5a9a24a937cc32a88f1c0530dc1c000016cab831a8a920c6a2caba1aa8e91aaca1830aadae86a0ca38cabaa92298acaba4a0e86d89a1aa2c8c8cb4b80daa24aca489ac2d8ea82aca90a9b88cb68a9aa9a0a2378c429c8b1bc530e01c000013ecd8a28aed8cb28a29b8aac8a188e928d89a6c8c69aa0c28d8d8e82ac238d0ad89a5ba3a4aa8ad18b8c8e98ed2a8e90a29a898a0a2eca89a58b1a8a8caaaca1884378c12988b1bc510d01a0000110ea968baa8d8cbaa8928cba48ac8caa8a92a4aa9ac28e928caa8863ad0b8a8b180e82cbaaa9ac63ad8a88ad88cb8292eca818cb1aa31ac898a89a4a98d22da698837cc02948a1c4510d41b00000e2fad48eaac23aa8a8ab8cb228aad8a288a90ac4aecb0aa38c5a98a9582caa8ad2ca9a4ad89a3a4a8189ad8aa1ac898ca29aa58ea8a0d48ae2e8aee2c1aa88d632c384c42a48d1c4560e81d00000b4ea0988a9ae91830ad8cb1aa8ac6a0e8a2ca30b8d8a1aab4a28a2a9aa92ac8aca8ad68ad2989a9aa28ca90aba8c5a88ca88c69ba21a8ada4b8a898ae98c8a918e9374c32a08c1c4540e41c000008718862ac8c8d698892a8cab2ca3aec8c22d8caac1ae0e82e2928a858ca3a48a89a958cb88c2eca9228bac8a8c8d889a968ac8d6218ac8cbb1a2a8ad8aa1a8d8908364c028c861b4520d81900000598a89aca092daaca98aa98a5a8a4838c68aab1aa286a8b2982aca2ada188c4aa94aa38988ad8aa9888a91a898d2a8d22988ae89a98269830aaa9698c48ca0db18e358ba280851a8500d81c000002c20c88a96ca898a4a8aa9ac621aa8aa482a9a1aca298aca0c838d4aa1a8cac631888b8aa92a898ca0c6ca818ca22c8a9894a2a8688a0a2858c6988a0c624828180308aa2407616c420a41300000000 else (if g < 2 then 0x8dba22948ae98caa2ae9b891a831baa98da88c58b2c8c8cae8e948e2a9898c62ad232aa98d0a98e9a8aa8a9aa3b4ad1aca86a9a8b188b6cab8caa81aa88cac6a398c92ac901d0570e41c0000594c48d8ea9a25a96aaaa92c8d8c629ac2aca868a298eec0baa8d1aaad0aea8928e9b0b8e9a4a92cb8a8a2ada9a4aa8ead0aa9a92aa92d8ca4acaab0a2a929898ca939cc92b4911cc560e01b000056652aa8caa988a86eca8a98b8dab18c4829aaba9a3885a9b698e988ae85a9886a2db188a2182aacad1a8a88a298e9b1a929a9acad8d89a48d8db830ab88b5ac8c8e390c82b48e1c4570f01d000053819aaa9895898c6ada98a8b2e2ad2a988aa968b8a898da982ad89a98c48cb8988db8e3a1a8ac1836cab8a98aa8ad18aaad688a69b8b48cb18a6d898918a98ca82d390c62a88e1c8550dc1b0000509dad8e30a2a9aad1aab8c4aa389bb83629a82863a9aa9aaaa9698ae82ac0b8ba92aac8e81ae0ec69a8aa1a389ac8aa81aea0d4aa0c63a4ba88a2e96988a9ae38c8394c72a48c1c0530dc1d00004db8d8cbac2aca6d88a2ec18aa58aac8358a38daa8c8da0c6258c8b8c89aeb18ad18ab4aad89ab29aa2858e0adb58ca89acac8bb28a0c8db89a920daae89ac8c6d8a3a0ca2b8931d8580e81d00004ad0aa98ca92ed898ca4ac8e88ba968a38e92a8a31aca9ba8ada18caac18a8e98c58aa892ca98ec8aa96a98a8b8cb29895a8e2a920da88ed29a38dad2daa8c2aac4a39cca2b08e1d0570ec1e000047e9a8b1aaa860cbaac1aa358da098e8c8c8ab60ca85b8e8982da18ab8cac8cba0ada8a28da9aa28c8c8b5a82da8aa95aae0daa8caa8da8aac2ac0aae0c5aa2c8da0384c52a88d1c0560e01a00004508d8e0e90adaa1ba09b4ba8aeae8b58908eec8ac5aa3a928db8cb0ac60d8c8e8cb0aa298c8322db1a8acb886a92d82edb8daa8c829a6d8aaa9a1aaaca8c8ba8a9a3acce2c08f1cc5a0ec1d0000421d88d8318caac4b8aa98a8e84ad8e288c8d8daa8caec8c2daaa868a8ada609a1aab4a9228ad80cae8aa82e318da68ad890a8bb2ca2acaaca98a4b8c583ba958a84380c52ac8b1c0550e81c00003f3da9aaa2c5a298aba929a8adb0a969a830aaaae960db89a3a4898ad8e298cb2d82ecb18c1aeca0e86d8ca36898aca92a2d20e9aa291aaa88db82caeab18da9b8313a4cb2c0911d4560e81e00003c54ac48c88eeca82a4aa8aaca8630b8aa8a8d62ada9aa388b8aec18ad8ab580e969a918ba92e0c88a91aab18da8aa2db698c1a8c8388babb5a8a9a8318aa8c0ba89388c72b08e1c0560dc1a00003972baca3b0a928a3a94ba8929a9a4baa229a9298aea8aaaa9b4a88862ac6c8ae9b0b8a2eaca988aec2b18a290baa8cad8aa98a98e96a298d830a9a9a4a89ac8e0c838cc62a48b1c0510d81b0000368fe8ca48da34aab28c4b80e968aee8b6d8a8c8c4adaa218cb48dbae948e318aa9224b8ea92e28a8aaa8aaac6a9aa98a860eec1ba25aaa2ad8cb0ba328a90ac638c39cca2ac901c8560ec1b000033a8b0b8a8c6a1ba2ec4aae2aa92ea91a8a9aa38cae8ad28a3a929886a9a90aba8c1885b8cb0bbae3890a9aac8a0a98e30b8b28cb1ac8d8c8cac635ae8ac4838e88c390c72a48b1c4540e41c000030c4b8a5b8aa968a982c63a8caa5b88da1aaa989a28ed28868a8ad2d8988a9a4b8eda0a9ac69a8da3a28c4baa6888d1b8cb5aa28da2c2ca88daa8e8ad83a892ae98d3a0cb2b4931d0580e81e00002ddc else 0xa2ecba24baa8c8c2ecad2d831a0e9acaae0cb89aa4ada2dbac88ca389aa8a9a89a38e948e0e969acb69ac88cb2c89a8298aa982a9a8aa884aca6d8caaa4ae0ca3a0cb2b08c1c4530dc1e000087abac6da83898d88c89ad68a8aaed28baa8e848a4aab28aaa84a8a4ba0db2aeac6acab890a2e8aa958a30b898ca2b0a35aa2da6a0cae8aba5aaa292aa91a8e98ac8394c92a8901c4550e81b000084c6eaada88d1a38c2cae9236988ba89a4a8d6308cba4a9a3ac8e32cb8a8b688698aca2bb8caaa86a8ac28e95831aae9884a82aaec2898c6a8d8aaba848d8cad8d8d39cc92b4901cc550e81f000081dfa4aa30a2e862ec6ba5b89ac2baacb8e8a860daaa8a6a9a8aa88adba862ca92caec4a2b4a0ec48d18a4ba8a28ead0b83ac18c6caaa8a4a88d69a98d2cbaaaac4a3a0cb2ac8f1c8570e81f00007ef732b898cb8c8c6d89a609aa98a3ac62ec628ae989a4aab8c48caa32caec62c8cbb0ad088ca8e362d0b8e928aad489aa2cab1aa2d8e8ac6aa0ad8cba2a98e298a4394c82ac8f1c4570e81d00007c12aaca8aaad8a2d8aadaac2a0a88da98ca2a9a8db8da98a3ac2c8db08ab188e918848cacb18cb8ca896e28cbaa358ca98caa0db89a69895aa288e2ac5a9582caae398c82b08d1cc580e81d0000792ca8cac5a862a8b18e98adb4aa8a8a98d8eaa868c48ae82eaaca98a48ab0a9aa968a2860eac8aacab589b88c698989a4a8ada98cabb1884a2d6a0aec8aae88da2d390c82ac8e1c8560f01e00007648a298a9a3a18ada2ca6d8baad22ac8d8ac8a8c8ab6298d82ee82dada898ac4a8b2d8c8eca92b0b8cae8acaa2aca258c4b88e90aeae8a920e9aa38c2ada4a98cb039ccb2b0901c8550e01c00007361ba38d689aa81a8ae3589b1889aac892ca8ecb1baaa89aac0b8ab2c8d68aab891aa8a8aa2cbba38c8292a4b83a588d4ac8eac2d8e3188e98ca328ec2ca918bb0b39cc92b8901c8550e81d0000707a8989b8c6caa9ab18a5a9a8a9aa28ab18aa8bab28e90aa94aa8b6c889aa98aa8e858d68aab18caaca8ae298ca98aa818e358c688e358aada268aad80e8a2ca868388c52a48c1bc520dc1a00006d98ed18eac8baa868ba358ad889aac5b830a9aae8b0a3a98c69a831a8caaca8aa4baa3a98a8a9ac5a30aad89a282da8b6295bb829aa62d8a9829ba4ad18ed88ad893accb2bc911d4590f01f00006aad6320da8aa928ada8d8a1ac8c63588b8ea1aea94ae8d18989a9a69aa0ecb08c6da268aaa8a488ed89ba2aaac2aac1aae8a5a98d2d8cb8aa92da389898d8a9a4aa39ccc2bc921d0590ec1d000067c62ad88a9a30aa8b58c8c8aacbb188d0b8e298a30a38acb18aa9aa98a68e8aad6aa28ad83ac4b8aadaaa96a8aca2e2c8da2c18ca888cb18c48eaad8c89a4a9ae9138cc82b0911c8540d81f000064e38a2c8c4bbaa18e91aa258a68ec4aa8ca0db4b8e98cae8629a5b8e858a1a9834aec8e8a28b0b8e298da98e98d22acb1ae28caa2da38c0b8b2b8e8a8ca98eba48d3a0cc2c0921d85a0e81f000061fb8ca5ba288e9aaa9aaa98a0adaaa2ba848c4aac6a8acaa2cb18a8daaea89830ae88b8edaaaa5b88a860c6eda2a8b5890baa328a98ec8c698aac69898c609ae2c2394c72ac8e1c8540dc1b00005f16e288e3a848d5aaaa698cbad898e2d898a2e298ac8d1aa9aa8a2a9234b8ca3588aecae0cb1b82982cb2e298d48e8489a5ae0e88ba888e98e098cac8da88aaad5a390c72a48c1c8550e41e00005c32)) else (if g < 4 then 0xaaa8a90aaa98a8aea4829a8eaad0aa9a25a86ca38d1baa98a891a969aa2da82923b1aa8ba9a4b88d29a838c6caaa98c6e2a9aa89a62da1b8eaa96a8ca92a988e39ccb2bc921d8580f01e0000b61b98c8ee318c5aec1a2da8d2aca8a1a8ea8a2cb1b828a4baac8db88a94aa9aba8aed8e2ac4a8a895aa0928b8aac8ac6a8c48baaac2e0da21aaaaec8c69ba30ad893a0ca2b4911cc550ec1f0000b333adb08c18d8c8ac29baacb58cb48da9588a88e0d1a8b1aaec2a4aca98da21aaa8c898ac60ca9bba0c63a8eca29a98ba5a88e2e98922c68aa329aaec4b8da1a8ac398cb2ac8f1d0580e41e0000b04da6d8ac2eb08890aaada9aa28e92aaacada8c8ca922d82acb69ad8c8928cb8ca92caae96262e92288daa329ac2aad0aa92cb8aaae958da96ca9898988ad2e3a983a4ce2bc921d45a0f01c0000ad6498ab2caca4a98ed1a8a28ca8ba98b6090adaa482da89aaa8b8286ada1aaa35ac89b6a2c4aaa28aaa8ae92a86298caaaa9aa98962d58aada0ae8aaca8c4a3b4a2390c62ac901c8560e81d0000aa80aca58c4ae329aad8c62cb4a0c8daa28a98ba98c589b68acaa0ca3589a5aa3ac1a8c6a8dae86aa0a8a4adab4a9898a2d1ba8aaa9ba82cb8dba0a2daa29a8b8c5a3a4cb2c0921d85a0f41c0000a79729aa6d8c28c6a8daaad8e29b0b8c2898da31aa2aca29b83189b8ca2da18ea988e98c4a31a8d88d698d63aaac62c6a48daa98b890bae0ea8ad224b8a29aa38d29398c92b4901d0570e41c0000a4b18cada4a8183ac58e3acae9898ca9a4a9ba88e3acb8a9b28c22ec298e2c1ae88c60988aa8ed6a8b8aa8aa98a8adaab898acb2acac8c0aaaa928cb8cacbb1a8890394c92ac8c1c4550e01b0000a1ccaa35ba0eeca5a988e86a30bac8e29aaa858caaa2b0bab4a0ec6a89892cad08a8d8caac4aea38ca298cb1abadaca4a88c898aa488eeca09ad698cba89aaaaca213a0c92ac901d4570e41d00009ee4aa8aec18ee8c2294aca8acbac8c8d4b8e320e9a5892cba2989aa38c235acaaab8c6a98c8988a38d8d2e98caea4a0e982daa92a85b8ea8aca3a8c2ca88ed22ad839ccb2b4901c8580ec1c00009bfd8a348b69aa248daada258c8c8cb62a91aa9aa9a89a38aca4ad2c8ad62da9a18cac8c298cada4b82c4aaab1a2bacaeaaaca0920dba1acaa4aa2e92a9a980db2ca39ccb2bc921d0580e01d0000991638cac8e96da0ee98c2286989aca5b8308caaa91aad6c8d8cac6a2a86e8c4a84a2bb48d1aa88ca6d82ecaaab8ed8a2d8ae92ad89a2891aaa8a4bba218eda860d13a0c92bc911d8590e41d0000962eabac8ca86e88ad2c8988a9a9698262d8ca85ba9ae2a4aa9a92aae84b8cad2ca98d892caaa4a8b4b8a3aae98292aa98a9a8c82d8c2e9a3aca288d6a8a98ca268a394c72b48e1c0540dc1a00009349e8a98d29889a3ae868ed2ac8cad1a8a8d4aaa9ac2e0c62ec5aab8ae86ca298ab2da0e84838e9a8c6a890bbad23a928d8aaeac688a8e86a98e318a982ca31aac139cca2b48f1c0550e01b0000906288adb489aadaaa8c69ac4a88eda84a21abaab188e98ea988c8aa9aa2d22cb18da9a4aa84b8ca2b189ab8bb2a90a9aac8ac689884b8aa98a5aa8db8a968d8a8c2394c72b08e1c4560e01d00008d7db8e84acaee0acaa8e82da98e9a89ad1ae26da8ca28dad8a8b18c68aaa98da8b4a8b4b82c698ca9ab20cba0c6a58ca918e38ae862d8d83a4aa8ea9629b5898a983a8cc2b48f1c8540ec1d00008a93 else (if g < 5 then 0xb902 else 0x0)))
def lword (i : ℕ) : ℕ := (lData (i/16) >>> (624*(i%16))) &&& ((1 <<< 624)-1)
def uData (g : ℕ) : ℕ := (if g < 3 then (if g < 1 then 0x50b77156b1171b1d555da55531d3155b1ab15d511955235d5611b52595dc555ad535b5a41955b56159750719711d25b13113591d71531c1d15a595351b6595553e0d82dc991e85a0f01f00102cdb835d5585559435dd195975251707558d356d915d55a51359555553551b653554595755855d231b55d91955595557515d12371da591431d919691b536955d15593e8da2f09c1f45d0f020001029e154b71171971941ad1da51471971b7196351d31912d955974371da31d71971495545b49571d2dc5b495355dad59552d1d8c55091dd313575558975455b50d55943e4db2f09e1f85e0f01e001026e89556155354596591b5b55154d51d315d259545961745257131b551965591db1d131db4171b5753552b57135d361554351ad51955b59547135359551b74371d573e8dd2f0a02006010422001023ee531d431d3153135d051d25b4535b5534d355ad31116d9711475d25913117595475b54719531d535555351594d9552d31b5b55d45d8b5255750971155b17617773e4db2f89f2086110c20001020f5513775259113591b1c1b456354535497135d171956b5158db11dd9547523551b5d5c15ad1456b195da5519471d1637195d9635c71b551d2571594631d1b4971d3e0da2f49e1f85f1001f00101dfd158d6597059531ad597053131db197131a35551ad37135535146355b5537553534d5b1adc719412595751b53511d2dc6b13635535c6d15db071b131531ac75a53e0da2f09d1f45f0fc1d00101b053196b1c71306371d1951596595b576175c530497515b54b1ad355555ad15d9151b136c5da15b1d31d52c6d95595553113559158b71a5dc53195d9554c5585b153e0da2e89d1f05d0f81e0010180d1b571d551719151345b45d5d5ad591855d0d94749515b75147415b7701975b718535d25d951d2d1d31dd53135857197595197535369531b65b13155d3185b5173f0de2f89f1fc5f0fc1f001015115304d5375156d314553631969595d955ad31165d1595531d2dc4b1b71585b53755a55196941975d5191d95a45345b45db137551d158b545d2517135c563745343dcda2e89b1e85b0f41d0010121a975d51d151571d2597564534b71594db1b1dad359471ad35523129475da5d97524552595312d5c5341dd8955d315535c71b55155c6b54753715b6517591db4313f8de2f49c1f0601042000100f1cb654971550b7158d595525b594d3553752158d37135da59714371d369534c195535715ac6b51dd1d9525971718b15631db115d95855d35955c191da51d34d5b53f4de2f49d2005e1042000100c1f1b55b6358d31dd36d146359585b5163719531d5531d4b535594db5751d2545375351525d135b71b549591db551b69755318d31d9514691dd15b7174db13534d7408e0304a220461100220010091d5919541db4375515ad15b1b536971d37191c5695355d1d857531b554d355b4971d31a15594b516b575d13497547753195355635d558d555d0d35dd0c50dc55a9400e22fca11fc611001e0010061d75551db5531563175b15b4b75945b51719595519576171d5591b1d3135c55dd15b15597695a5915b551d318d95d58d35751d856d15955d5b15ad150dc558dd5d414e4308a320c621082000100318955d915595b1b6591b1db497171377174955535d5c558db55355a5b7195d5d34d71975b1956b15b713575175976c55add136955d95d5a5d5d965b7759576b777460f7354b42486e1302900100000 else (if g < 2 then 0x115d95d4b7449715b5965c1597591d1da314531d91965956311d2d31318d585c550b5d1dd16d1b135d31d3055157459514971971d91c5d8dd90635b191591b553d0d52d0971ec5b0f41e00105c47535d55191135355d55371b11ad555b19551b541da117558d5315b646971c531d2518b777151918954555b5c49555b455941ab1b55295a5dd91247559555718953d4d62d8981e45c0f41d00105952589535471ad515add43745111db4c4b55237075951b6d519455b741705177637135d29156d3755355957525535b53197163518b5350d5537159459143753545d3e0d92ec9c1f05c0ec1d0010565ad095b6350534c5b55b195d1b515d341715db15d95a11b6b5159713056b1346595535d9749515553515251d2db194dd15b5531b4651531495d2d55d25b4550c773dcd92e4981f05c0f821001053631b1c135718b15359750631b718d595d9551d095d5305535554b705d59505195b151d0db7555155712b13591d5196b5185b5555956154b71745b71355859546953ccd62d8991ec5c0fc1e001050705b691b545b555297151759135946d5355595531dc1b6150c5db4356d31b55d25955197056d95531b505c595558c6375d835c5525c52116971b54b71d306d15b73e4d82e89d1ec5c0f42100104d7705558d59555596b557152345631c55955594b5312117635d15d58595d58c55a531597591b185571374158db1d2419752971d91763705a5b5306591b52d175b473d0d52e09a1ec5d1001f00104a835535152595c715db0637141759476d355317158d418b75751b57195b1d11b53691d50c5919545d5d2914b55d35965553531d9550b476b55d241b558d306d35453dcd72e49a1e85c0f41c0010478c311b07561596dc550d15b52457595317591d3195255d25475959553752552d35191955d5595419191db1a537531d2c1859771774b1558db1d2351630769771453d0d62e09a1e85e1001e00104498311dd9651a951d376b50d595291d2d9758153631b1db115d691b56352175555534b71b1a315691115b594b553545b5651d8dc75db06b0719759653559559071d3e8da2e89c1f461100200010419ea95455952d1525b1b515319751a51b5435dd12b71194751d0d35158b5519535b4559535951ad5555945155259536371d7553515d8944b5551d1495c7531d77503d0d72e4991ec5c0f81f00103eaa3575b1345137555525b7418c55b635165db0595b51d95535555035ddad17055d25d6345d2591b1575352b55c19515dd495456b1531195b5c71d315b1196d35533ecdb2f49c1f05d0f82000103baf196d1710b5375159713125771895949715534195dac637754194b7156b195d8c5516450db51d1d0d946b1c5dd25d15847596354553555974b594b716915c5d5b3dcd92ec9b1f46010822001038b81d359191b45d171b511365591b75156c195315db155d952dc1d0b517435d1555ab5519515b55ad44b41d375552471359691d3715184637413559519659555d343d0d52dc971e45a0ec1f001035c49555b44d55943771352d9134d15ac5183559719536912355dd55d35d31553547695c1b471b6b1d35d311546d311db56d145d31355515b13495a5971a917552353e4d92f49f1f05b0ec1f001032cb531d459535b51a975d1b5534d94495b4d1118c55b617135c1a5515965955b5363525d71295155355a35d5c51596b15b54534c75d235747534c595c535555591c3e0d82e49c1f45f0f81e00102fd3 else 0x169705d58b5477191691955552b15d16b06d351355950b5155171854951c775589158d975b454d5119751b54753506b11d8d14555b1563571635155d8955a5353c0d12d0971e45b0f41e00108b8e77191b7136951555da53718c52d51315358db055356b515555251d5b05a550975495b117071dd31d536b063753195b1c5174b19191ad3517555d94535531b4b13d4d52dc981ec5c0f41f00108899951da41d52551dad9531a55550b7131b151d359541976d118d558b713755a595149716153597555b052d954555a459515315c5355b1d3585134b75545b7491b13ccd42d8991e0590f81f001085a6946d95b459553553169557175311351b5b155945d8dc5d2519431d91ac1d165d35971a30758591db1b47195957135c5d95555837454c5d523159554d1d9517453d8d62e0981ec5c0f01e001082b0913691b195594564517594b7115291b6d95c5155952558d5b534553491b7555759191b531596d1d5a45a175d19541965971c1595251d835536b55552514635753c8d62e0991e0590f01f00107fbe8b1718dd1d25551351a5955d2b15518d15ad11d0d1b7155d952d9596591b71a471d5a91c191375b6d459531915b7069555d3471355953476b5443116311dd8553d0d62e0991e85a0f01c00107cca19176db547159745a3171b5d59136d3115355b1347135d45d85db115b51197115d8d4971358c135c1b19701d371a955301ad5d5d15a41d35b5455d5d235c43153d4d52d4971e45b0f41f001079d5595c76b718b534d151d52db5559534d51b5150dd1d0519559191db169063555585d45b1d25b5555d9518959158463535195d1955d25d15953197557712b1175c3d8d52d0981ec5a0fc20001076df52b58d315231751b54553753541b546594195d34db1c5b1d594d31591355595513157516971951b517595359531c18d5531d1715c5d91b456b0755912b151add3d0d62e0981e85c0f81f001073eb311d91d35595059134971db58307553556175b5536d5951359158d918c1d953594b7135c15ab55491955349716177457535c135c5365b1951c531555ab5547553d4d92e8991f05d0f81f001070f62b1d0d955715ac5b706531359175371765945dd5295d4315b523419718d1255db19517550d5753149531d174b74758471da518b5831d45970552dc5d151536593d0d42d4961e45b0ec1d00106e0271c75a95519594d3515b55b195195319553591952dd515343595b4171b15d555a9110d5512b1d36d13595b5515245d8db0771a91d0d35d35165d91ad45d2b5073d8d62e09a1e85d0fc1f00106b0c12dd145d15b54761537431197109176531b52375b13534db513136d4595515369531d235155b45375116d15d31da15165b5515376359545b15771150b19715563c8d42e0971e85b0f81d0010681a371d54941d8db15712b453515217555753555b530715b55591b63541da5d9555945597551ad45117552d558d174719474b714c5315171b074595711d235537573dcd72e89a1e85c0f42000106523581713451ab71953554b1d319637718dd15215b51753594c18975d0d195635359134951c5175b7052571b715d517531d318555ac5596351d9534b5555235112d3c8d52d4971e45c0ec1d0010623113771b1c5317631d5315851371597197156db15319691d35558d74941d8db14c5b13519554b5d91775859137552c535915895d150d555ab5171d5511ab5555853d8d62e0991ec5b0f01e00105f3b)) else (if g < 4 then 0x55845235d35536471d358b54552db515d91b41b4945594dd1b1d50dd189531b4374631b71525d6975259151da517555351b70596d51d0b713134971c5d85d1d33d8d82e49a1f45c0f81f0010bac81144d97551b595161714d59534b74196b1971b531d15163515da954595ac56318d313569531d1b1db156b5559143575b129715131b55d519535db5451b456b133d4d82e89b1f45e0f4200010b7d36d17063705359631594d53556b195359511c558d17463747497136318d591b15535555971b559615550b47555ab11515465d19515b14d5b58b1955b4595589553c8d52d4971e85a0f41e0010b4e158d5351d095d196d15b4d3151235595d31d91946b1961547135b1d2353065d919536b516db19531c718c550d35551b57131310dd95d1535c519697555d2d15b43ccd42d8991f05c0f4200010b1eed313135d05b531b4375535354b112535b7191515b115ac1b50dd5d0d5515d15c535b5031b691d0955dc4b196b061555d291d55971345356c59551db5615371ad3d0d62e09a1ec5e0fc210010aefa505c5d171971dd1d5b1b514719465c5b1db1351d11db5c55295510d519547594b5161525b1241dad15b615551da555ac1a3771771150351d94655b471d2d37113ccd32d0941e45c0f41f0010ac079631b53196351d4c55b69557435b1415b4971955b4718b713185753196171595351651975817595d96155631943555b5855d349194b71565954712b75d1535543d0d62dc971e85b0f41f0010a913911d8354597691b7190756375549075b50b55b1d5595353751465c5591b515a461559759631c5a3518551d0d3456b51b6b06355d15b4dd5d11b637471155d3043d0d52dc961e85b0f81c0010a61f918c1d23747553713196b591ac56b195311da5575b53505596b1509554617534b515713769711b1d195b1c5b11531b1c69541d31a95d5b19555718b518b1b4d13ccd52d8971ec5a0f41e0010a32c19531755a955dc1945d5a317435c531531955d53545596318d3713131dd5195535d5ad45b531d585d55215c758951555b15915b4c136971db1943189551d25b53d4d62e09a1ec5a0f01d0010a037169755521185db53151b6156355d955b15a5d41d3195569559530715da549719741da519591da51716315d25d5596c1da5351ab7075d9631a1525d15958d56353d8d82e09a1f05d0f81e00109d415b1a47191b16951d5b12d35c131b71374c5d29775144956455a595355513471b455d9518535db5d50d3714315d34913453575491918315b6318db5174b44b71b3ccd52d4981e4580f42000109a4e195154558d3596db05a45d3435555b4591853541355d31535c435d15d8374534d31b1d95d8dc59451b541895371b1415dc55ad3195a5d51d3197159635474c553c8d32d89a1f05b1001e0010975c3591971c750d31963705a5971b591d6b11541d15b75095155a5b1c1d34c631b711d313157555a5135d97018d713631da354695ac7185591b550dd91b19176d313ccd52d0991e45c0f41f0010946915b5525d515b131d55dd0d111b5305743595d2549704b55d349711b555550d355352d15d25b53565509711b7145dd154955455b531158d952d97175031d5b1a53ccd42dc981e85a0f41f001091761b15b55b5d0c531d1319753755558d15525691b7750d535d951514d615950b7714151197055b115d8d1b5d319585d31945771b5315dd8d54b135d117552d53553e0d82e4981e8601042000108e7e else (if g < 5 then 0x10bdbe else 0x0)))
def uword (i : ℕ) : ℕ := (uData (i/16) >>> (624*(i%16))) &&& ((1 <<< 624)-1)
def fval := value fword
end OMA.A079411.Compact

namespace OMA.A079411.Compact

def allFrom (p : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (start+n) && allFrom p start n

theorem allFrom_sound {p : ℕ → Bool} {a len i : ℕ}
    (h : allFrom p a len = true) (hi : a ≤ i) (hj : i < a+len) : p i = true := by
  induction len with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl, he⟩ := Bool.and_eq_true_iff.mp h
    by_cases hx : i = a+n
    · exact hx ▸ hl
    · exact ih he (by omega)

def fRow (k : ℕ) := checkedWord fword k (min 1024 (1000005-k*1024))
def eRow (k : ℕ) := verifiedEnvelopeWord fword lword uword k (min 1024 (65537-k*1024))

end OMA.A079411.Compact

namespace OMA.A079411.Compact
abbrev OnRange (predicate : ℕ → Bool) (start stop : ℕ) := ∀ k, start ≤ k → k < stop → predicate k = true
theorem joinRange {p : ℕ → Bool} {a b c : ℕ} (hl : OnRange p a b) (hr : OnRange p b c) :
    OnRange p a c := by
  intro k h₁ h₂
  by_cases hh : k < b
  · exact hl k h₁ hh
  · exact hr k (by omega) h₂
end OMA.A079411.Compact

namespace OMA.A079411.Compact

def levels : ℕ → ℕ → ℕ × ℕ
  | 0, n => (value lword n, value uword n)
  | d+1, n =>
    if n ≤ 8192 then (value lword n, value uword n) else
      let lo := (levels d (n/2)).1
      let hi := (levels d ((n+1)/2)).2
      (min (n-(levels d hi).2) (fval (n+1)-1), max (n-(levels d lo).1) (fval n))

def lval (n : ℕ) := (levels 5 n).1
def uval (n : ℕ) := (levels 5 n).2

theorem levels_correct {f : ℕ → ℕ} (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfMono : Monotone f) (hlip : ∀ x h, inc f x h ≤ h)
    (fa : ∀ n ≤ 1000004, fval n = f n)
    (base : ∀ n ≤ 8192, value lword n = (envelope f n).1 ∧ value uword n = (envelope f n).2)
    (d n : ℕ) (hn : n ≤ 8192*2^d) (hN : n ≤ 200000) :
    levels d n = envelope f n := by
  induction d generalizing n with
  | zero =>
    simp only [pow_zero, mul_one] at hn
    exact Prod.ext (base n hn).1 (base n hn).2
  | succ d ih =>
    rw [levels]
    by_cases hs : n ≤ 8192
    · rw [if_pos hs]; exact Prod.ext (base n hs).1 (base n hs).2
    · rw [if_neg hs]
      have hbig : 2 ≤ n := by omega
      simp only [pow_succ] at hn
      have hsmall : n/2 ≤ 8192*2^d := by omega
      have hsmall' : (n+1)/2 ≤ 8192*2^d := by omega
      rw [ih _ hsmall (by omega), ih _ hsmall' (by omega)]
      dsimp only
      have hl := (envelope_le hf0 hf1 hlip (n/2)).1
      have hu := (envelope_le hf0 hf1 hlip ((n+1)/2)).2
      rw [ih _ (le_trans hu hsmall') (by omega), ih _ (le_trans hl hsmall) (by omega),
        fa _ (by omega), fa _ (by omega)]
      have hy := short_envelope_rec hf0 hf1 hfMono hlip n hbig
      exact Prod.ext hy.1.symm hy.2.symm

end OMA.A079411.Compact

namespace OMA.A079411.Compact

def radiusCheck (a b lower upper p q add : ℕ) : Bool :=
  let deficit := 73205081*b - 100000000*lower
  let excess := 100000000*upper - 73205080*a
  let difference := max deficit excess - 100000000*add
  decide ((q*difference)^200 ≤ (100000000*p)^200 * a^129)

theorem radiusCheck_sound {a b lower upper p q add t v : ℕ}
    {alpha : ℝ} (ha : (73205080:ℝ) ≤ 100000000*alpha)
    (hb : 100000000*alpha ≤ 73205081) (hq : 0 < q)
    (h : radiusCheck a b lower upper p q add = true)
    (at' : a ≤ t) (tb : t ≤ b) (lv : lower ≤ v) (vu : v ≤ upper) :
    |(v:ℝ)-alpha*t| ≤ (p:ℝ)/q * (t:ℝ)^(129/200:ℝ)+add := by
  let deficit := 73205081*b-100000000*lower
  let excess := 100000000*upper-73205080*a
  let d := max deficit excess-100000000*add
  change decide ((q*d)^200 ≤ (100000000*p)^200 * a^129) = true at h
  have hpow := of_decide_eq_true h
  have hR : ((q:ℝ)*d)^200 ≤ (100000000*(p:ℝ))^200*(a:ℝ)^129 := by exact_mod_cast hpow
  have hpw : ((a:ℝ)^(129/200:ℝ))^200 = (a:ℝ)^129 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (a:ℝ))]
    norm_num [Real.rpow_natCast]
  have hre : (q:ℝ)*d ≤ (100000000*(p:ℝ))*(a:ℝ)^(129/200:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 200 ≠ 0)).mp
    rw [mul_pow (100000000*(p:ℝ)) ((a:ℝ)^(129/200:ℝ)) 200, hpw]
    exact hR
  have hmono := Real.rpow_le_rpow (by positivity : 0 ≤ (a:ℝ)) (by exact_mod_cast at' : (a:ℝ) ≤ t)
    (by norm_num : (0:ℝ) ≤ 129/200)
  have hd : (q:ℝ)*d ≤ 100000000*p*(t:ℝ)^(129/200:ℝ) :=
    hre.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  have ht : 0 < (q:ℝ) := by exact_mod_cast hq
  have hr : (d:ℝ) ≤ (100000000*(p:ℝ)) * (t:ℝ)^(129/200:ℝ) / q := by
    apply (le_div_iff₀ ht).mpr
    simpa [mul_comm (d:ℝ)] using hd
  have dl : 73205081*b ≤ 100000000*lower + (d+100000000*add) := by dsimp [d,deficit,excess]; omega
  have du : 100000000*upper ≤ 73205080*a + (d+100000000*add) := by dsimp [d,deficit,excess]; omega
  have dl' : (73205081:ℝ)*t ≤ 100000000*v + (d+100000000*add : ℝ) := by
    exact_mod_cast show 73205081*t ≤ 100000000*v + (d+100000000*add) by omega
  have du' : (100000000:ℝ)*v ≤ 73205080*t + (d+100000000*add : ℝ) := by
    exact_mod_cast show 100000000*v ≤ 73205080*t + (d+100000000*add) by omega
  have lo := mul_le_mul_of_nonneg_right ha (show 0 ≤ (t:ℝ) by positivity)
  have hi := mul_le_mul_of_nonneg_right hb (show 0 ≤ (t:ℝ) by positivity)
  have scaled : (d:ℝ) ≤ 100000000*((p:ℝ)/q * (t:ℝ)^(129/200:ℝ)) := by
    convert hr using 1 <;> ring
  rw [abs_le]
  constructor <;> linarith

end OMA.A079411.Compact

namespace Stream
def pop4 (a : Nat) : Nat := (0x4332322132212110 >>> (4*(a &&& 15))) &&& 15
def dep4 (m x : Nat) : Nat := (0xfedcba9876543210ecc8a88064402000da94921852141210c880800040000000b65c3a9836543210a448288024402000921412181214121080000000000000007edcba98765432106cc8a880644020005a949218521412104880800040000000365c3a9836543210244828802440200012141218121412100000000000000000 >>> (4*((m &&& 15)+16*(x &&& 15)))) &&& 15
def spread256 (x : Nat) := (x ||| (x <<< 256)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def spread128 (x : Nat) := (x ||| (x <<< 128)) &&& 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff
def spread64 (x : Nat) := (x ||| (x <<< 64)) &&& 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
def spread32 (x : Nat) := (x ||| (x <<< 32)) &&& 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
def spread16 (x : Nat) := (x ||| (x <<< 16)) &&& 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
def spread8 (x : Nat) := (x ||| (x <<< 8)) &&& 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
def spread4 (x : Nat) := (x ||| (x <<< 4)) &&& 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def spread2 (x : Nat) := (x ||| (x <<< 2)) &&& 0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
def spread1 (x : Nat) := (x ||| (x <<< 1)) &&& 0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555
def spread (c : Nat) : Nat := spread1 (spread2 (spread4 (spread8 (spread16 (spread32 (spread64 (spread128 (spread256 ((c >>> 112))))))))))
def allEven : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def diffWord (c : Nat) := (spread c ||| allEven) - 2*((c >>> 21) &&& 1)
end Stream

namespace Stream

def rank : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x => x%2+rank n (x/2)

theorem rank_le (i x : ℕ) : rank i x ≤ i := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    simp only [rank]
    have := ih (x/2)
    omega

theorem rank_add (i j x : ℕ) : rank (i+j) x = rank i x+rank j (x/2^i) := by
  induction i generalizing x with
  | zero => simp [rank]
  | succ i ih =>
    rw [show i+1+j=(i+j)+1 by omega]
    simp only [rank, ih, Nat.div_div_eq_div_mul]
    rw [show 2*2^i=2^(i+1) by ring]
    omega

def lay (x : ℕ) := (0xfffefbfaefeeebeabfbebbbaafaeabaa >>> (8*(x%16)))%256

private theorem rank_mod_four (i x : ℕ) (hi : i ≤ 4) : rank i (x%16)=rank i x := by
  interval_cases i <;> simp [rank, Nat.div_div_eq_div_mul] <;> omega

private theorem rank_mod_eight (i x : ℕ) (hi : i ≤ 8) : rank i (x%256)=rank i x := by
  interval_cases i <;> simp [rank, Nat.div_div_eq_div_mul] <;> omega

set_option maxRecDepth 2000 in
private theorem nibble_check : ∀ x y : Fin 16, ∀ i : Fin 9,
    rank i.val (lay (15-dep4 x y)) + rank (rank ((i.val+1)/2) x) y = i.val := by decide +kernel

private theorem pop_check : ∀ x : Fin 16, pop4 x=rank 4 x := by decide +kernel

def byNibble (o a b : ℕ) : ℕ → Bool
 | 0 => true
 | n+1 =>
   decide (o%256=lay (15-dep4 (a%16) (b%16))) &&
   byNibble (o/256) (a/16) (b/2^(pop4 (a%16))) n

theorem nibble_rank {o a b n : ℕ} (hc : byNibble o a b n = true) :
    ∀ i ≤ 8*n, rank i o + rank (rank ((i+1)/2) a) b = i := by
  induction n generalizing o a b with
  | zero =>
    intro i hi
    obtain rfl : i=0 := by omega
    rfl
  | succ n ih =>
    have ⟨hr,ht⟩ := Bool.and_eq_true_iff.mp hc
    have eq := of_decide_eq_true hr
    have low (i : ℕ) (hi : i ≤ 8) : rank i o + rank (rank ((i+1)/2) a) b = i := by
      have h := nibble_check ⟨a%16,by omega⟩ ⟨b%16,by omega⟩ ⟨i,by omega⟩
      have ti : (i+1)/2 ≤ 4 := by omega
      change rank i (lay (15-dep4 (a%16) (b%16)))+rank (rank ((i+1)/2) (a%16)) (b%16) = i at h
      rw [←eq,rank_mod_eight _ _ hi,rank_mod_four _ _ ti,
        rank_mod_four _ _ ((rank_le _ _).trans ti)] at h
      exact h
    intro i hi
    by_cases hs : i ≤ 8
    · exact low i hs
    · obtain ⟨k,rfl⟩ : ∃ k, i=8+k := ⟨i-8,by omega⟩
      have tail := ih ht k (by omega)
      have hp := pop_check ⟨a%16,by omega⟩
      change pop4 (a%16)=rank 4 (a%16) at hp
      rw [rank_mod_four _ _ (by omega)] at hp
      have h8 := low 8 (by omega)
      change rank 8 o + rank (rank 4 a) b = 8 at h8
      rw [show (8+k+1)/2=4+(k+1)/2 by omega,rank_add 8,rank_add 4,rank_add (rank 4 a)]
      norm_num only [Nat.reducePow] at tail ⊢
      rw [hp] at tail
      omega

def layout (d v : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => decide (d%256 = lay (v%16)) && layout (d/256) (v/16) n

private theorem lay_table : ∀ v : Fin 16, ∀ i : Fin 9,
    rank i.val (lay v) = i.val/2 + rank ((i.val+1)/2) v := by decide +kernel

theorem lay_rank {d v n : ℕ} (hc : layout d v n = true) :
    ∀ i ≤ 8*n, rank i d = i/2+rank ((i+1)/2) v := by
  induction n generalizing d v with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    have ⟨hl,ht⟩ := Bool.and_eq_true_iff.mp hc
    have eq := of_decide_eq_true hl
    have low (i : ℕ) (hi : i ≤ 8) : rank i d=i/2+rank ((i+1)/2) v := by
      have h := lay_table ⟨v%16,by omega⟩ ⟨i,by omega⟩
      change rank i (lay (v%16)) = i/2+rank ((i+1)/2) (v%16) at h
      rw [←eq,rank_mod_eight _ _ hi,rank_mod_four _ _ (by omega)] at h
      exact h
    intro i hi
    by_cases hs : i≤8
    · exact low i hs
    · obtain ⟨k,rfl⟩ : ∃ k, i=8+k := ⟨i-8,by omega⟩
      have tail := ih ht k (by omega)
      have h8 := low 8 (by omega)
      change rank 8 d=4+rank 4 v at h8
      rw [show (8+k+1)/2=4+(k+1)/2 by omega,rank_add 8,rank_add 4]
      norm_num only [Nat.reducePow] at tail ⊢
      omega

end Stream

namespace Stream

theorem rank_mod (n x : ℕ) : rank n (x % 2^n) = rank n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [rank,rank,show 2^(n+1)=2*2^n by ring,Nat.mod_mul_right_div_self,ih,
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

def joinBits (width x y : ℕ) := x%2^width+2^width*y

theorem rank_join_small {j w : ℕ} (hj : j ≤ w) (x y : ℕ) :
    rank j (joinBits w x y) = rank j x := by
  rw [←rank_mod j (joinBits w x y),←rank_mod j x]
  congr 1
  unfold joinBits
  have hD : 2^j ∣ (2^w : ℕ) := pow_dvd_pow 2 hj
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hD _),
    Nat.mod_mod_of_dvd _ hD, Nat.add_zero,Nat.mod_mod]

theorem rank_join_large {j w : ℕ} (hj : w ≤ j) (x y : ℕ) :
    rank j (joinBits w x y) = rank w x + rank (j-w) y := by
  rw [show j=w+(j-w) by omega,rank_add,rank_join_small le_rfl,show w+(j-w)-w=j-w by omega]
  have eq : joinBits w x y / 2^w = y := by
    rw [joinBits, Nat.add_mul_div_left _ _ (by positivity : 0<2^w),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), Nat.zero_add]
  rw [eq]

def sliced (x y shift : ℕ) := joinBits 1024 x y / 2^shift

theorem aligned_window {F : ℕ → ℕ} {D : ℕ → ℕ} {j : ℕ}
    (localCode : ∀ k ∈ Finset.Icc (j/1024) (j/1024+1), ∀ i ≤ 1024,
      F (1024*k+i) = F (1024*k)+rank i (D k)) (t : ℕ) (ht : t ≤ 1024) :
    F (j+t) = F j + rank t (sliced (D (j/1024)) (D (j/1024+1)) (j%1024)) := by
  let k := j/1024
  let a := j%1024
  have hj : j = 1024*k+a := by dsimp [k,a];omega
  have ha : a < 1024 := by dsimp [a]; omega
  have h0 := localCode k (by simp [k]) a (by omega)
  rw [←hj] at h0
  let Z := joinBits 1024 (D k) (D (k+1))
  have hstart : rank a Z = rank a (D k) := rank_join_small (by omega) _ _
  have h := rank_add a t Z
  have h1 : F (j+t) = F (1024*k) + rank (a+t) Z := by
    by_cases hb : a+t ≤ 1024
    · have H := localCode k (by simp [k]) (a+t) hb
      rw [show j+t=1024*k+(a+t) by omega]
      rwa [show rank (a+t) Z=rank (a+t) (D k) from rank_join_small hb _ _]
    · have he := localCode k (by simp [k]) 1024 le_rfl
      have H := localCode (k+1) (by simp [k]) (a+t-1024) (by omega)
      rw [show 1024*(k+1)=1024*k+1024 by omega,he] at H
      rw [show j+t=1024*k+1024+(a+t-1024) by omega,rank_join_large (by omega) _ _]
      omega
  unfold sliced
  change F (j+t) = F j + rank t (Z / 2^a)
  omega

end Stream

namespace Stream

def window (D : ℕ → ℕ) (x : ℕ) :=
  sliced (D (x/1024)) (D (x/1024+1)) (x%1024)

def word (F D : ℕ → ℕ) (k : ℕ) : Bool :=
  let s := 512*k
  let y := F s
  decide (y ≤ s ∧ F (1024*k) + F y = 1024*k) &&
    byNibble (D k) (window D s) (window D y) 128

theorem word_sound {F D : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) (hK : k < 976)
    (hc : word F D k = true)
    (enc : ∀ m < 976, ∀ i ≤ 1024, F (1024*m+i) = F (1024*m)+rank i (D m))
    (i : ℕ) (hi : i < 1024) :
    F (1024*k+i) + F (F ((1024*k+i+1)/2)) = 1024*k+i := by
  let s := 512*k
  let y := F s
  obtain ⟨hr,hd⟩ := Bool.and_eq_true_iff.mp hc
  have ⟨hy,anchor⟩ := of_decide_eq_true hr
  change y ≤ s at hy
  change F (1024*k)+F y=1024*k at anchor
  change byNibble (D k) (window D s) (window D y) 128 = true at hd
  have mid (u : ℕ) (hu : u ≤ s) (j : ℕ) (hj : j≤1024) :
      F (u+j) = F u+rank j (window D u) := by
    apply aligned_window _ j hj
    intro m H
    have hm := (Finset.mem_Icc.mp H).2
    exact enc m (by dsimp [s] at hu; omega)
  let j := (i+1)/2
  have hx := nibble_rank hd i (by omega)
  have O := enc k hK i (by omega)
  have A := mid s le_rfl j (by dsimp [j];omega)
  have B := mid y hy (rank j (window D s)) ((rank_le _ _).trans (by dsimp [j];omega))
  rw [show (1024*k+i+1)/2=s+j by dsimp [s,j];omega,A]
  change F (1024*k+i)+ F (y+rank j (window D s))=1024*k+i
  rw [B,O]
  change rank i (D k)+rank (rank j (window D s)) (window D y)=i at hx
  omega

end Stream

namespace Stream

open OMA.A079411.Compact

def D (k : ℕ) := diffWord (fword k)

def regular (k : ℕ) : Bool :=
  let c := fword k
  goodRanks c && decide (mode c = 0 ∧ except c = 0) &&
    layout (D k) (rawBits c) 128 &&
    decide (k=976 ∨ compactField c 1024 = fval (1024*(k+1)))

def row (k : ℕ) : Bool :=
  regular k && (if k=976 then true else word fval D k)

def rangeCheck (p : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | len+1 => p (start+len) && rangeCheck p start len

theorem range_sound {p : ℕ → Bool} {start len i : ℕ} (hr : rangeCheck p start len = true)
    (hl : start ≤ i) (hu : i < start+len) : p i = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    have ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp hr
    by_cases hs : start+len=i
    · simpa [hs] using hx
    · exact ih ht (by omega)

theorem equal_rank (n x : ℕ) : prefixRank n x = rank n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [rank,prefixRank,ih]

theorem word_local {k i : ℕ} (hc : regular k=true) (hi : i≤1024) (he : k<976 ∨ i<1024) :
    fval (1024*k+i) = fval (1024*k)+rank i (D k) := by
  obtain ⟨rest,hedge⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨rest,hLay⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨hr,hmode⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨hm,hx⟩ := of_decide_eq_true hmode
  have expr (j : ℕ) (hj : j ≤ 1024) :
      compactField (fword k) j = baseValue (fword k)+rank j (D k) := by
    have h := word_prefix hr hm hx hj
    have lay := lay_rank hLay j (by omega)
    change rank j (D k) = j/2+rank ((j+1)/2) (rawBits (fword k)) at lay
    rw [equal_rank] at h
    simpa only [lay, Nat.add_assoc,baseValue,rawBits] using h
  have atIndex (j : ℕ) (hj : j<1024) :
      fval (1024*k+j)=compactField (fword k) j := by
    change compactField (fword ((1024*k+j)/1024)) ((1024*k+j)%1024)=_
    rw [show (1024*k+j)/1024=k by omega, show (1024*k+j)%1024=j by omega]
  have base : fval (1024*k)=baseValue (fword k) := by
    simpa [rank] using (atIndex 0 (by decide)).trans (expr 0 (by decide))
  rw [base]
  by_cases small : i<1024
  · exact (atIndex i small).trans (expr i hi)
  · obtain rfl : i=1024 := by omega
    have h := of_decide_eq_true hedge
    have hk : k≠976 := by omega
    rcases h with h|h
    · exact (hk h).elim
    · rw [show 1024*k+1024=1024*(k+1) by omega,←h]
      exact expr 1024 le_rfl

end Stream

namespace Stream
open OMA.A079411.Compact

set_option maxRecDepth 12000 in
private theorem words1 : rangeCheck row 1 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words33 : rangeCheck row 33 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words65 : rangeCheck row 65 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words97 : rangeCheck row 97 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words129 : rangeCheck row 129 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words161 : rangeCheck row 161 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words193 : rangeCheck row 193 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words225 : rangeCheck row 225 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words257 : rangeCheck row 257 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words289 : rangeCheck row 289 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words321 : rangeCheck row 321 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words353 : rangeCheck row 353 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words385 : rangeCheck row 385 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words417 : rangeCheck row 417 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words449 : rangeCheck row 449 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words481 : rangeCheck row 481 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words513 : rangeCheck row 513 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words545 : rangeCheck row 545 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words577 : rangeCheck row 577 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words609 : rangeCheck row 609 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words641 : rangeCheck row 641 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words673 : rangeCheck row 673 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words705 : rangeCheck row 705 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words737 : rangeCheck row 737 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words769 : rangeCheck row 769 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words801 : rangeCheck row 801 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words833 : rangeCheck row 833 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words865 : rangeCheck row 865 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words897 : rangeCheck row 897 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words929 : rangeCheck row 929 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem words961 : rangeCheck row 961 16 = true := by decide +kernel

theorem allRows {k : ℕ} (hk : 0 < k) (hm : k ≤ 976) : row k = true := by
  by_cases h481 : k < 481
  ·
    by_cases h225 : k < 225
    ·
      by_cases h97 : k < 97
      ·
        by_cases h33 : k < 33
        ·
          exact range_sound words1 (by omega) (by omega)
        ·
          by_cases h65 : k < 65
          ·
            exact range_sound words33 (by omega) (by omega)
          ·
            exact range_sound words65 (by omega) (by omega)
      ·
        by_cases h161 : k < 161
        ·
          by_cases h129 : k < 129
          ·
            exact range_sound words97 (by omega) (by omega)
          ·
            exact range_sound words129 (by omega) (by omega)
        ·
          by_cases h193 : k < 193
          ·
            exact range_sound words161 (by omega) (by omega)
          ·
            exact range_sound words193 (by omega) (by omega)
    ·
      by_cases h353 : k < 353
      ·
        by_cases h289 : k < 289
        ·
          by_cases h257 : k < 257
          ·
            exact range_sound words225 (by omega) (by omega)
          ·
            exact range_sound words257 (by omega) (by omega)
        ·
          by_cases h321 : k < 321
          ·
            exact range_sound words289 (by omega) (by omega)
          ·
            exact range_sound words321 (by omega) (by omega)
      ·
        by_cases h417 : k < 417
        ·
          by_cases h385 : k < 385
          ·
            exact range_sound words353 (by omega) (by omega)
          ·
            exact range_sound words385 (by omega) (by omega)
        ·
          by_cases h449 : k < 449
          ·
            exact range_sound words417 (by omega) (by omega)
          ·
            exact range_sound words449 (by omega) (by omega)
  ·
    by_cases h737 : k < 737
    ·
      by_cases h609 : k < 609
      ·
        by_cases h545 : k < 545
        ·
          by_cases h513 : k < 513
          ·
            exact range_sound words481 (by omega) (by omega)
          ·
            exact range_sound words513 (by omega) (by omega)
        ·
          by_cases h577 : k < 577
          ·
            exact range_sound words545 (by omega) (by omega)
          ·
            exact range_sound words577 (by omega) (by omega)
      ·
        by_cases h673 : k < 673
        ·
          by_cases h641 : k < 641
          ·
            exact range_sound words609 (by omega) (by omega)
          ·
            exact range_sound words641 (by omega) (by omega)
        ·
          by_cases h705 : k < 705
          ·
            exact range_sound words673 (by omega) (by omega)
          ·
            exact range_sound words705 (by omega) (by omega)
    ·
      by_cases h865 : k < 865
      ·
        by_cases h801 : k < 801
        ·
          by_cases h769 : k < 769
          ·
            exact range_sound words737 (by omega) (by omega)
          ·
            exact range_sound words769 (by omega) (by omega)
        ·
          by_cases h833 : k < 833
          ·
            exact range_sound words801 (by omega) (by omega)
          ·
            exact range_sound words833 (by omega) (by omega)
      ·
        by_cases h929 : k < 929
        ·
          by_cases h897 : k < 897
          ·
            exact range_sound words865 (by omega) (by omega)
          ·
            exact range_sound words897 (by omega) (by omega)
        ·
          by_cases h961 : k < 961
          ·
            exact range_sound words929 (by omega) (by omega)
          ·
            exact range_sound words961 (by omega) (by omega)
end Stream

namespace Stream
open OMA.A079411.Compact

def firstRank (i : ℕ) := decide (fval i = fval 0 + rank i (D 0))

set_option maxRecDepth 12000 in
private theorem firstRanks : rangeCheck firstRank 0 1025 = true := by decide +kernel

theorem initial_word (i : ℕ) (hi : i ≤ 1024) : fval i = fval 0 + rank i (D 0) :=
  of_decide_eq_true (range_sound firstRanks (by omega) (by omega))

def rawRow (n : ℕ) := decide (fval n = if n ≤ 1 then n else n-fval (fval ((n+1)/2)))

set_option maxRecDepth 12000 in
theorem start_regular : rangeCheck rawRow 0 1024 = true := by decide +kernel
set_option maxRecDepth 12000 in
theorem end_regular : rangeCheck rawRow 999424 581 = true := by decide +kernel

end Stream

namespace Stream
open OMA.A079411.Compact

theorem certifiedWord (k i : ℕ) (hk : k ≤ 976) (hi : i ≤ 1024) (hend : k < 976 ∨ i < 1024) :
    fval (1024*k+i)=fval (1024*k)+rank i (D k) := by
  by_cases hz : k=0
  · subst k
    simpa only [Nat.mul_zero,Nat.zero_add] using initial_word i hi
  · exact word_local (Bool.and_eq_true_iff.mp (allRows (by omega) hk)).1 hi hend

theorem recurrence_all (n : ℕ) (hn : n ≤ 1000004) :
    fval n = if n≤1 then n else n-fval (fval ((n+1)/2)) := by
  by_cases first : n < 1024
  · exact of_decide_eq_true (range_sound start_regular (by omega) (by omega))
  by_cases last : 999424 ≤ n
  · exact of_decide_eq_true (range_sound end_regular last (by omega))
  let k := n/1024
  have hk : 1≤k := by dsimp [k];omega
  have hK : k < 976 := by dsimp [k];omega
  have hc := (Bool.and_eq_true_iff.mp (allRows hk hK.le)).2
  have hword : word fval D k = true := by simpa only [if_neg (by omega : ¬ k=976)] using hc
  have H := word_sound hk hK hword (fun m hm i hi => certifiedWord m i hm.le hi (Or.inl hm)) (n%1024) (by omega)
  rw [show 1024*k+n%1024=n by dsimp [k];omega] at H
  rw [if_neg (by omega : ¬n≤1)]
  omega

theorem agrees {f : ℕ → ℕ} (hz : f 0=0) (ho : f 1=1) (bound : ∀ n, f n ≤ n)
    (recur : ∀ n, 2≤n → f n=n-f (f ((n+1)/2))) : ∀ n ≤ 1000004, fval n=f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [recurrence_all n hn]
    by_cases tiny : n≤1
    · rw [if_pos tiny]
      rcases show n=0 ∨ n=1 by omega with rfl|rfl
      · exact hz.symm
      · exact ho.symm
    · rw [if_neg tiny]
      have hu : (n+1)/2<n := by omega
      rw [ih _ hu (by omega), ih _ (by have := bound ((n+1)/2);omega) (by have := bound ((n+1)/2);omega)]
      exact (recur n (by omega)).symm

end Stream

namespace OMA.A079411.Compact
end OMA.A079411.Compact

namespace OMA.A079411.Compact
theorem fval_agrees {f : ℕ → ℕ} (h0 : f 0 = 0) (h1 : f 1 = 1) (hle : ∀ n, f n ≤ n)
    (hr : ∀ n, 2 ≤ n → f n = n-f (f ((n+1)/2))) : ∀ n ≤ 1000004, fval n = f n :=
  _root_.Stream.agrees h0 h1 hle hr
end OMA.A079411.Compact

namespace OMA.A079411.Compact
def smallEnvelopeRow (k : ℕ) := verifiedEnvelopeWord fword lword uword k (min 1024 (8193-k*1024))

private theorem checkSmallenvelope0 : OnRange smallEnvelopeRow 0 4 := fun _ => allFrom_sound (a:=0) (len:=4) (by decide +kernel)
private theorem checkSmallenvelope4 : OnRange smallEnvelopeRow 4 8 := fun _ => allFrom_sound (a:=4) (len:=4) (by decide +kernel)
private theorem checkSmallenvelope8 : OnRange smallEnvelopeRow 8 9 := fun _ => allFrom_sound (a:=8) (len:=1) (by decide +kernel)
theorem smallEnvelopeAll : OnRange smallEnvelopeRow 0 9 := (joinRange checkSmallenvelope0 (joinRange checkSmallenvelope4 checkSmallenvelope8))
end OMA.A079411.Compact

namespace OMA.A079411.Compact

def meshWidth (previous code : ℕ) :=
  let tag := code%8
  if tag = 7 then (code/8)%512 else previous+tag-3

def meshTail (code : ℕ) := if code%8=7 then code/4096 else code/8

def meshRun (lower upper : ℕ → ℕ) (H p q add last : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, _, _ => decide (a = last)
  | n+1, a, previous, code =>
    let width := meshWidth previous code
    let b := a+width
    decide (b ≤ H) && radiusCheck a b (lower a) (upper b) p q add &&
      meshRun lower upper H p q add last n (b+1) width (meshTail code)

def wordStart (word : ℕ) := word%1048576

def meshOk (lower upper : ℕ → ℕ) (H p q add : ℕ) (words : ℕ → ℕ) (k : ℕ) :=
  let w := words k
  meshRun lower upper H p q add (wordStart (words (k+1)))
    ((w/1048576)%128) (wordStart w) 0 (w/134217728)

theorem meshRun_sound {lower upper : ℕ → ℕ} {H p q add last a n previous data t v : ℕ}
    {alpha : ℝ} (ha : (73205080:ℝ) ≤ 100000000*alpha)
    (hb : 100000000*alpha ≤ 73205081) (hq : 0 < q)
    (lmono : ∀ i j, i ≤ j → j ≤ H → lower i ≤ lower j)
    (umono : ∀ i j, i ≤ j → j ≤ H → upper i ≤ upper j)
    (hv : meshRun lower upper H p q add last n a previous data = true)
    (hlo : a ≤ t) (hhi : t < last) (hlv : lower t ≤ v) (huv : v ≤ upper t) :
    |(v:ℝ)-alpha*t| ≤ (p:ℝ)/q * (t:ℝ)^(129/200:ℝ)+add := by
  induction n generalizing a previous data with
  | zero =>
    change decide (a=last) = true at hv
    have := of_decide_eq_true hv; omega
  | succ n ih =>
    let b := a+meshWidth previous data
    change (decide (b ≤ H) && radiusCheck a b (lower a) (upper b) p q add &&
      meshRun lower upper H p q add last n (b+1) (meshWidth previous data) (meshTail data)) = true at hv
    obtain ⟨hc, rest⟩ := Bool.and_eq_true_iff.mp hv
    obtain ⟨hb', step⟩ := Bool.and_eq_true_iff.mp hc
    have hbH := of_decide_eq_true hb'
    by_cases ht : t ≤ b
    · exact radiusCheck_sound ha hb hq step hlo ht
        (le_trans (lmono _ _ hlo (le_trans ht hbH)) hlv) (le_trans huv (umono _ _ ht hbH))
    · exact ih rest (by omega)

theorem mesh_all {lower upper words : ℕ → ℕ} {H p q add count t v : ℕ} {alpha : ℝ}
    (ha : (73205080:ℝ) ≤ 100000000*alpha) (hb : 100000000*alpha ≤ 73205081) (hq : 0 < q)
    (lmono : ∀ i j, i ≤ j → j ≤ H → lower i ≤ lower j)
    (umono : ∀ i j, i ≤ j → j ≤ H → upper i ≤ upper j)
    (hv : ∀ k < count, meshOk lower upper H p q add words k = true)
    (hstart : wordStart (words 0) ≤ t) (hstop : t < wordStart (words count))
    (hlv : lower t ≤ v) (huv : v ≤ upper t) :
    |(v:ℝ)-alpha*t| ≤ (p:ℝ)/q * (t:ℝ)^(129/200:ℝ)+add := by
  induction count with
  | zero => omega
  | succ n ih =>
    by_cases ht : t < wordStart (words n)
    · exact ih (fun k hk => hv k (by omega)) ht
    · exact meshRun_sound ha hb hq lmono umono (hv n (by omega)) (by omega) hstop hlv huv

end OMA.A079411.Compact

namespace OMA.A079411.Compact
def originMesh (k : ℕ) : ℕ := (if k < 39 then (if k < 19 then (if k < 9 then (if k < 4 then (if k < 2 then (if k < 1 then 0x1e71ba6b76b31d2c9b0e4b18c56f143be2c8a4b4e72b32c4e8ab8bbc030d40 else 0xb2d584968b8c471963baeb56a994474463256f768c5b6d3596e907c031b7c) else (if k < 3 then 0x3247f4cb1b8544a331286a1b42ea2636846493e151a26944ce840693bc032ff6 else 0x36621a08d43495e856526747488d94bc8ca2c8d2c212f9b5b9146c917c034166)) else (if k < 6 then (if k < 5 then 0xaad8e52575889e385e2a5b4996d89d298ffa6d81ff43271869e662c9917c035454 else 0x2c2e3929317c8b7eba644b1c9a3943538e171c4ca5da465657eac2cf2efb5957c0365ce) else (if k < 7 then 0x18ba69434736f10186fece7dcc4a540a7df32c8ba5c39fd2e7a4c5662caaa59197c037bf6 else (if k < 8 then 0x589055e633516b1c9d09d29f27fa89579a51e8adc951aa3157d7216164596fac8187c039812 else 0x15336b41890b74a85b0a4683303694482a40f0c48374a5512e137c03ada7)))) else (if k < 14 then (if k < 11 then (if k < 10 then 0xd1ff88e894904764a95b60cabd4b6db6d0d3b712d04aaa8e54d0afc03bc38 else 0x6d0fde9e3e870f2eaed94c2ef96d8ca3cb93472d0e02474b122f85bd256922e0ffc03ca2d) else (if k < 12 then 0x21304ae0a4094d8307480266f1335f33f26df4dfca76ab690c954b29a749efc54213c03df2a else (if k < 13 then 0x13713a9ca9286c522aa9addac9c4b85c3854a0453031f00df84d103c03f9ad else 0x35f8f472c4d475d31a2efac26e265bf6b653e71a4de51f6127eaa4ba9cddae8c78b7c04047c))) else (if k < 16 then (if k < 15 then 0x3ae1df8733451ad8482e89922a721fe553611bd6c84f7376a7928ce9ce1eca59a7c0418ee else 0x6ae26917a6e90d2a33509be3c8b253e632c72cb262e6333f680c863875133af8d1ebc0438a7) else (if k < 17 then 0x44ee4e5161b33515a9dc097ba72565598a7cca257256662e4449f5113c044fa7 else (if k < 18 then 0x26b0a6c35d62e2934914d315174d3f235f94aae32b28e38996d1bb9abc0465fb else 0x8504e171698e7ec3673873a522a562b18a68e2a968924869694a623598bc047ffe))))) else (if k < 29 then (if k < 24 then (if k < 21 then (if k < 20 then 0x42d49617bd68566375439b6cb56934949328b8504943a73c7165059dbc049ab8 else 0xd299a6706d3652851e4ceaa8ed31933d15270a3d885967ab552cfaa96bd64bfc977c04b4c3) else (if k < 22 then 0x36ce34945314d0c8ddb049fdb94271c44aecd7887ea85c49b58a257b495d13f92bc04c99f else (if k < 23 then 0x9c4e8912a8dc18b397461e04dbd092f282019f1bf8421940ec8d1728dbc04db68 else 0x2450c7326ea1508de66b8d26e99108394d08a288b91511788d810a7c04e7c8))) else (if k < 26 then (if k < 25 then 0x8e287171c36b6e270d751adbaa14ad3205336944e271d30893c04f086 else 0x2097aa853cb4a0c9a852904551a544b449469ac2367450b8f30e8b7c04fa18) else (if k < 27 then 0xda71486a6cc3852a3233512b51adc2589396634dba13513b089bc050586 else (if k < 28 then 0x2271518c71d6a4618f3434ca1ca16f24591552553a2365b69c5206bc050e1c else 0x12969d6cc7224d54e0aa445c55431b345a226db21fe318e9a1877c0514c7)))) else (if k < 34 then (if k < 31 then (if k < 30 then 0x238e255b6e291c31b0dfad28718e4514cd44728948d26ad4206fc051bc8 else 0xaa2afa42ec349c2cf9b2dd384aa4528b22c5e72171d71c52c2e877c052309) else (if k < 32 then 0x15bd30cd642a94b78cad3521970cfe95baec6e46dacaa4ab4a8a3c052d7d else (if k < 33 then 0x372447f5513e32a698c92887df75471ecdbdcb6c76177ccdc5a129f32bd3371917c053ac2 else 0x2ff58b1e16cbbdb451269e6fe4efcfbea24a1f8c8fe91219c93fd47ec366499e94e98f93212de1c98ef247c0555ca))) else (if k < 36 then (if k < 35 then 0xa7eabf945d2b2a293fe54cc4d7652fd4c725fbaf295a33a1b942767de99e7c3a79a395c9559197fc05774d else 0x15985ff0a8de1234e931f58cfd1b7a4da84d9ea10e5c03e7282e88ec52da43acd29d31d3bc10ea9fc05997e) else (if k < 37 then 0x446f292312a84b025fae137daa3a826640c95fb4eaae43238aa14c4616bc05b7ac else (if k < 38 then 0x32a410188b6ea69949469329a88389a2d2090cbb886dca9475e871103c05cc1f else 0x96374b4c36ca70a75351b89aaa44cc8aa6928696a27226984bc05d5e6)))))) else (if k < 59 then (if k < 49 then (if k < 44 then (if k < 41 then (if k < 40 then 0x8a18a3913b0d51b51a4a27144954d4512aa2b1469aa948502fc05d968 else 0x8936a28ea91a69a6cc8a890c8643219635126d44aa4d35582bc05dbe4) else (if k < 42 then 0x32b6e385a6d46d951c85b4e271b692b138a29226944aa69823c05de31 else (if k < 43 then 0x6e271a6eb88351c6e46d42db7128e48db8d36dc6d36d98d017c05dfd2 else 0x7136d451391a4a255c90b7198dc52b6298dc32b89b69432013c05e13b))) else (if k < 46 then (if k < 45 then 0x4dd4d18b351b89c5217294e2b226d9ae454d3226928db5181fc05e2d2 else 0xe34a56eb8d4b1a0b74654651548b38d435451c6a3a63c6a5582bc05e524) else (if k < 47 then 0x6db8d0d0d6164554e666e8daad3b254323a2913ad375c6d073c05ea1a else (if k < 48 then 0x14b6dd2a56cbb2c55d2e358d9825069cc856758cb18ac1a3310b3c05f392 else 0x52144be493ed99b6c8dc913e89611b6ec69aa6c2ca62da6c8de66b88907c0600fd)))) else (if k < 54 then (if k < 51 then (if k < 50 then 0xab4662d0923d55a79474b8dd34b2e210a6e10fd648fc85dd6c1a536a12bc06128b else 0x5224eca69455ead2778ca3c6529914a89330ae24e96e137bae175d54937c0623ac) else (if k < 52 then 0x1d3d5993bf4b49113972cdfda367864989b7e32a37f66be4cfecc8b3074ed64b7cb35a8d167c0637c6 else (if k < 53 then 0xaaaa89845353330b69324c5d26d2a60e4cfed24c7e997ca68e252e13528a1c3c065215 else 0x948bf3c43f5323fcc4891ad1c2071527faa689c189bca3ca70b28f8b14ba74b8b157c066ab6))) else (if k < 56 then (if k < 55 then 0x646a1c9d69d28a2afc49fedc86ada24ff0137971ac122e365147b892d2123c067e98 else 0xa940e1c92d195450d912143b1a38e03495fe72251c2b7d2b95a29f69943c069270) else (if k < 57 then 0x19928934812db1f77a605581a244ec0c6db10ffcad171cc484dd8c11bc06a6dc else (if k < 58 then 0x2b4ca21731355a6b1898d1bb6152351403eee5b2c45a6dd113ca0cfc06b6c9 else 0x1d0e328b28c259e0394e2b76632dfce9b152c766157b6e594ea64496a46ee903c06c5cb))))) else (if k < 69 then (if k < 64 then (if k < 61 then (if k < 60 then 0x12c921267646e6aa2a3099d3123882a597343924dba6135c1193f92bd1193fc06da94 else 0x12ccea5e6495a571b71c2f791c599523a5524c3d4a5d893cf5b693bc06ede7) else (if k < 62 then 0x5b129f184247a33c690f4e36223a13bc7deacad9d3969969c701db9efc5113cf96cadd711afc0705d6 else (if k < 63 then 0x142dfb59f710514692d3ac3a2c95e79645df4d8627380ab46073577d6fe6aacee3cd297a8a1f9263c072548 else 0x10430f62c30a249275f004822cb44768df521d9697f533d346b4ff3149d31433434d2d3c075289))) else (if k < 66 then (if k < 65 then 0x547f614497ea35525c574a3fab90fdd6cffd9ef9dfdb0da4edf332e399a3993bd2a8ad2998bc0775da else 0x225170c2b3859f5bf5e70c4ecae9e66f7ab13d522f7e5af58fb5255f9549d3dcda61ce9ad34b737384a47a37a47c0794f6) else (if k < 67 then 0x103d55533df49b4174474da290e8be8ab921f8219381091e21890e4a63a748b025fa0a1ea6f53be28bc07bf72 else (if k < 68 then 0x94d94861e81af30c1479ce29830a257277083429307465e69e0c549a99749b79476e51fbc07e2e4 else 0x268c98c5226d30bf8ec2dd2e945d8d28d17437eb84b703fe9ac374097c07f7a5)))) else (if k < 74 then (if k < 71 then (if k < 70 then 0x9370db0a55312aaa38a365d6e34a96e85fd90c71535cadaad04fc07fea7 else 0x114ae175b94d8d097b8de68ead58d191971b32c353a624ec4d867c0804f3) else (if k < 72 then 0x85bf0bdeb79c5354cb1ddc3489a82c51c92d843f18fba595168d7956ca2de31f20afc080cfa else (if k < 73 then 0x22be90fdd9e783bf68550e9cf1f233286feaace63148d9b1c36589c5546ebad16bc081f23 else 0x24a9ced24d74f16d2dcd46ec5a2546e273a5264a7491f3633132d66493045217c0839e1))) else (if k < 76 then (if k < 75 then 0x6d2ed7f735f991a7f5561b955183d655b5cfcdd323587cce7332b0f5a59f6961eaabeb229fa8fc085ea1 else 0x96a725b9ca55b5dbded0d38becd8e9bbdb63d8cb4ba6cfeb0ad93cd34540a8632fb2d3e630eb47b37c088da8) else (if k < 77 then 0xdd6ef71f0dff326c7c3634a89a1e9d231fd60748c4cb85b86b2fb5484f327a8cc8c34fc08c260 else (if k < 78 then 0x2afc4c34d4f5addb43e3a33fb3126bf98950e6df8e1f9d8dfe1cdd371f2dfedc7dda151137fba8f648 else 0x927c5)))))))
def originCheck := meshOk fval fval 600004 4 125 0 originMesh
def incrementMesh (k : ℕ) : ℕ := (if k < 43 then (if k < 21 then (if k < 10 then (if k < 5 then (if k < 2 then (if k < 1 then 0x290c8db4e35136db4db72171aaa26e26d455a51b4ea522534000000 else 0x291b69c6da8a351b6da6a471371b4d36e28d351aa9a8e1ab4000101) else (if k < 3 then 0x36db6db69c35b6db69aada8d371a6dc6db8d46a35132dd8b40001e1 else (if k < 4 then 0x450b6e0ad351c6db6db8936dd4e35146a35138e34d35139340002ef else 0x270d89c66b4d3a6195971c6cb8db89a6db8a2a6391351b6f4000425))) else (if k < 7 then (if k < 6 then 0x71c52151a89a89c6d46d489c4d54cc72411b8d46da66366813c000565 else 0x71c4d46da88d4db89c4e44dc6da8d271b52271465c6d485813c00065f) else (if k < 8 then 0x37144a44da8e389a6d96d38a36d96dd8db51b70c6e351a8ec00075a else (if k < 9 then 0x369b89b3298638a271c4e385389d463ae351c11b8949146ac000851 else 0x38d991a51c4da89389c2e2ada4da8dc4e531275c6da662974000975)))) else (if k < 15 then (if k < 12 then (if k < 11 then 0x1a8c4e2a634d38a271c4954a46db5257128cc3627138e2374000ac6 else 0x4a44e44e369c69389b8e251b35a2eb8d9a9d6dc66449b91017c000c49) else (if k < 13 then 0x6e24e18aa71186391b52254d31b90b75351b69b6da6a36e01fc000e0d else (if k < 14 then 0xa5c6934e46a29146ab4d4a9a71550c4e26ab71a6dd2e289817c00100f else 0x47289b6e449b552a8cb1388c70b70ca9a8a271d6db6d99101bc0011c5))) else (if k < 18 then (if k < 16 then 0x69b6e54948d34ea7128da6e38244a98a32e351a5616e36d823c0013b0 else (if k < 17 then 0xa8aa6c6db6d36e3551a9b7132e26da8d5adc45c2d56e38d81fc0015af else 0x6d371b35c521a9486491b6aa6938630e371531d38aa9aad81fc0017ff)) else (if k < 19 then 0x4d55138c4acd6dc703a939536d3a9d2db69b6dc4dc5136d82bc001a66 else (if k < 20 then 0x8a54dc66468c5644d389c8da4b36da6a550c4dc12a4e34d82bc001d1e else 0xa626eb3644db6ea49991a91b6a42d466a6a34e3513a1c6982bc001fb7))))) else (if k < 32 then (if k < 26 then (if k < 23 then (if k < 22 then 0xc5d6d350d6a071c4ea69d8c34da71b89a51451c7154dc31827c0021d8 else 0x71c69a6e26e989d28c9136e349e31371446489ca5c51a4e027c002452) else (if k < 24 then 0x4ac292c14362aa1a9c4ab4a2b128a36dc715519712ad37581fc0026de else (if k < 25 then 0x66c7216da55b71b6dc30c51b6db4a33634a44a1a1b899d4827c002994 else 0x104a08f615154ab6db8a265ccaa8e18d461ca9a4d35245226a027c002b8c))) else (if k < 29 then (if k < 27 then 0x82369566b6dc8db8548d99218da71295349b8d44ab2733582bc002e28 else (if k < 28 then 0x52352569254d5218955145237142f149d4da6a2a9a9246c82fc0030be else 0x9543166d2a92a8b51c6a290c69b9214d58d351bcda3144d837c0033cb)) else (if k < 30 then 0xa9591ac8651b8db2e46e34d37624d394b90b7235516a56c837c00372f else (if k < 31 then 0xa04e4aa9ac3aa3919313a9c4ca95c11389c5158a2a932e83b84bc003acc else 0x9aadc65b71c6a34e2a9c3154f246c8d429390bb255202bd8503bc003ea0)))) else (if k < 37 then (if k < 34 then (if k < 33 then 0xadb6eb69c6c2a5c31d6d461469d869cd26d66d971551c2e047c0042bd else 0x1b4a2ac27db8d3ae28a34905fa6a26d98ac6ccadb8daa698d434853c004773) else (if k < 35 then 0xab4db663acb7314da7218a9c6375c30c6cd32c3297423dca984fc004cc1 else (if k < 36 then 0x5542e36e45209144ac71425c55474b4a89528654d9a5a72053c00523c else 0x5d6db74b6cb72239c49a6ea512a82bcb6e285094b6aa71c4e057c005745))) else (if k < 40 then (if k < 38 then 0x1d8d568c6db2aba6c91291530d521a9b31ba5a0af85b4f34c23e84fc005c9b else (if k < 39 then 0x4e6e3502fd870b75975c69e2d290cc616db6cd7186ed6196d863c0061f9 else 0xe38cd6da8da2e36d291b6da69d6928948658c38c33cb2e9ad85fc0067a3)) else (if k < 41 then 0x34b00df65a6a921de19f53ad2aab51275b66b6a46734cb92971655853c006dc3 else (if k < 42 then 0x34e3894ac632b3138d475b661c6a719742be85f84fb54985b6a44d86fc00744d else 0x6e554b35488b66b55535d6e965ab1d4d336350d8ca8cd35867c007a83)))))) else (if k < 64 then (if k < 53 then (if k < 48 then (if k < 45 then (if k < 44 then 0x15465ca5b4d469d55574569252269e85d2ea89b6d10f731c61877c008159 else 0x450b89b6f385b4e372286a81c52341fe1beebac9a5b699622e946687fc0088a5) else (if k < 46 then 0x16111588c6dac21f6231c69b6e38db74451a75451a52b6964d883c0090a0 else (if k < 47 then 0x558aa2dc69b54c6d2cdb8d9623e198e34d46ab9136937146d08fc00996e else 0x279d29169ab1ba8c51a3a98c581b2eb556117a92a9cad26a097887c00a245))) else (if k < 50 then (if k < 49 then 0x56c94d4d470b4d44da55d35b6636d532445b5458d38daaa87fc00ab6f else 0x2aa7524f446036d691623b8a8f159a50ab129224a94262b08fc00b3f4) else (if k < 51 then 0x24304deab44be48e475b32465a50d6e3674322aa4a9a6e2b1b61083c00bcd0 else (if k < 52 then 0x7556b249e2cac618cca9c4ad859a6b75380a92b313a9272097c00c5b5 else 0x1d2dc30c35a8e4429b3093d6e96ec0d391c12fad3b2c2d9c9c42897c00cf39)))) else (if k < 58 then (if k < 55 then (if k < 54 then 0x350d919b5250a516b3536a242b5051c92ec89d12f91b50c911b109fc00d91b else 0x1386455a6da66a904ff2aa63138ac692a244638dc3924e0629e589fc00e308) else (if k < 56 then 0x8934a4751523ac38eb2f186c0db76415c5518226a48944a09fc00ecf1 else (if k < 57 then 0x137829e5415374b51c31b72c3228e854d5189790cc352b5c2657047d89fc00f6b8 else 0x18da58a7c8ab9053e14f614f54d9631479826d34d8bba49a6aa76c75a2a0abc01009c))) else (if k < 61 then (if k < 59 then 0xa449bad451d2d9b0a59b4b48654dd6e06dc2a54e0abd5244e0abc010bb8 else (if k < 60 then 0x711585fdc8e8bfd4aa6cd632ea234370e2e3ae2853a9e50b89d16fce0bbc011729 else 0x1c6dcad13101df52c35974371d35e2867da8c286d5156d351b518c3c012378)) else (if k < 62 then 0x9a8536a26d2caa66d4dc6dcc8a8d405a1cf513c2c6456a4aa0cfc013080 else (if k < 63 then 0x4b08e39a8c4d5a0c950834726197799663b5bc2fece84d393520b68bfc013e03 else 0x66a5836e9c6a88e54a3a2c9184d52db986dcc2911cf2a34ad64ba58e7c014b83))))) else (if k < 75 then (if k < 69 then (if k < 66 then (if k < 65 then 0x4b0a89236a65c8a394b6921ff4b21dfca4720d1a8c9b075ea6e3750efc0159cf else 0x5d224ad386a4dc4da5228e34db2178536abad32e174d1ab908f7c016917) else (if k < 67 then 0x18c927c74312a6db22baec49cb19a42f4c5228f10bcd19d08951d20ffc01796e else (if k < 68 then 0x65d68e89a2dc49b72432a71b65c90d6e9893a9431a8e382123c018ada else 0xa0ce290b52318b7612f93f8a62784349bca3cd6a38ea943a49f7151a79923c019d43))) else (if k < 72 then (if k < 70 then 0x174b770489fcc9532a9acb4e2277849ed28aacc475b4eb30373051937c01b097 else (if k < 71 then 0x19112fb869b84a4cf89a8a1d235d6899c91d534b849febb8a0ee26f323b1a6e937c01c3fb else 0x21c8a71ea4d6b05698d4123acb7542e35056d470d8497ea64eed92bc01d7cc)) else (if k < 73 then 0x1c251e9a7144cd9304d93bc2612f93f831d6ca90a9b225f447f2b62a78c2292fc01eae1 else (if k < 74 then 0x1b32a28f3288e64dc8c965915bb12054e25a4eee8af584bf59a494f9aa13bc01fe47 else 0x7153e4a88d539d3292da2c74ca2c76515fbd0c287adc8633538d18dc8a943c021252)))) else (if k < 80 then (if k < 77 then (if k < 76 then 0x1325533548da90d65e2af6c173a36b46c6ab8d96c967a75aa53ed414b1c15fc02279d else 0xb4d671b69269aed2c72ef318b2ac0aa746a019958b7d60d1b0c7195fc023db5) else (if k < 78 then 0x3a5bf9520c3d86d62e7aa440c3e96fb16e2cb2ff2df54d708a9ca2bac5cd18917fc025492 else (if k < 79 then 0x68bfcd66345de715fa90b74541e4db31a2cc3cbbd98fe31badb2c3aa42ef30b5e177c026c5b else 0x1191491a51498561e21d70a94bddd79a30bb69699c5c6a4062e897fc0283d1))) else (if k < 83 then (if k < 81 then 0x2aa987a2a1a60f1b464ee97ba70c7e173a39350932f89b6918f99fd8e0b158597f98f93297bc029bfb else (if k < 82 then 0x434f6654d395592d465f64259a7965b31e65b71d1246ab685cda89193c02b479 else 0xb1c0b070dfc3c59b79a7d8987565198d1b0e2613876b34ed64bacd4d9abc02ce82)) else (if k < 84 then 0x2244efe251965c71b755541d386ec0db50c872e9c4f156037742b367d8d5d1c3c02e9cf else (if k < 85 then 0xb9d1c5999d4b1cf8f30659 else 0x30d41)))))))
def incrementCheck := meshOk lval uval 200000 1 2 3 incrementMesh
end OMA.A079411.Compact

namespace OMA.A079411.Compact
private theorem checkOrigin0 : OnRange originCheck 0 4 := fun _ => allFrom_sound (a:=0) (len:=4) (by decide +kernel)
private theorem checkOrigin4 : OnRange originCheck 4 8 := fun _ => allFrom_sound (a:=4) (len:=4) (by decide +kernel)
private theorem checkOrigin8 : OnRange originCheck 8 12 := fun _ => allFrom_sound (a:=8) (len:=4) (by decide +kernel)
private theorem checkOrigin12 : OnRange originCheck 12 16 := fun _ => allFrom_sound (a:=12) (len:=4) (by decide +kernel)
private theorem checkOrigin16 : OnRange originCheck 16 20 := fun _ => allFrom_sound (a:=16) (len:=4) (by decide +kernel)
private theorem checkOrigin20 : OnRange originCheck 20 24 := fun _ => allFrom_sound (a:=20) (len:=4) (by decide +kernel)
private theorem checkOrigin24 : OnRange originCheck 24 28 := fun _ => allFrom_sound (a:=24) (len:=4) (by decide +kernel)
private theorem checkOrigin28 : OnRange originCheck 28 32 := fun _ => allFrom_sound (a:=28) (len:=4) (by decide +kernel)
private theorem checkOrigin32 : OnRange originCheck 32 36 := fun _ => allFrom_sound (a:=32) (len:=4) (by decide +kernel)
private theorem checkOrigin36 : OnRange originCheck 36 40 := fun _ => allFrom_sound (a:=36) (len:=4) (by decide +kernel)
private theorem checkOrigin40 : OnRange originCheck 40 44 := fun _ => allFrom_sound (a:=40) (len:=4) (by decide +kernel)
private theorem checkOrigin44 : OnRange originCheck 44 48 := fun _ => allFrom_sound (a:=44) (len:=4) (by decide +kernel)
private theorem checkOrigin48 : OnRange originCheck 48 52 := fun _ => allFrom_sound (a:=48) (len:=4) (by decide +kernel)
private theorem checkOrigin52 : OnRange originCheck 52 56 := fun _ => allFrom_sound (a:=52) (len:=4) (by decide +kernel)
private theorem checkOrigin56 : OnRange originCheck 56 60 := fun _ => allFrom_sound (a:=56) (len:=4) (by decide +kernel)
private theorem checkOrigin60 : OnRange originCheck 60 64 := fun _ => allFrom_sound (a:=60) (len:=4) (by decide +kernel)
private theorem checkOrigin64 : OnRange originCheck 64 68 := fun _ => allFrom_sound (a:=64) (len:=4) (by decide +kernel)
private theorem checkOrigin68 : OnRange originCheck 68 72 := fun _ => allFrom_sound (a:=68) (len:=4) (by decide +kernel)
private theorem checkOrigin72 : OnRange originCheck 72 76 := fun _ => allFrom_sound (a:=72) (len:=4) (by decide +kernel)
private theorem checkOrigin76 : OnRange originCheck 76 78 := fun _ => allFrom_sound (a:=76) (len:=2) (by decide +kernel)
theorem originAll : OnRange originCheck 0 78 := (joinRange (joinRange (joinRange (joinRange checkOrigin0 checkOrigin4) (joinRange checkOrigin8 (joinRange checkOrigin12 checkOrigin16))) (joinRange (joinRange checkOrigin20 checkOrigin24) (joinRange checkOrigin28 (joinRange checkOrigin32 checkOrigin36)))) (joinRange (joinRange (joinRange checkOrigin40 checkOrigin44) (joinRange checkOrigin48 (joinRange checkOrigin52 checkOrigin56))) (joinRange (joinRange checkOrigin60 checkOrigin64) (joinRange checkOrigin68 (joinRange checkOrigin72 checkOrigin76)))))
end OMA.A079411.Compact

namespace OMA.A079411.Compact
private theorem checkIncrement0 : OnRange incrementCheck 0 4 := fun _ => allFrom_sound (a:=0) (len:=4) (by decide +kernel)
private theorem checkIncrement4 : OnRange incrementCheck 4 8 := fun _ => allFrom_sound (a:=4) (len:=4) (by decide +kernel)
private theorem checkIncrement8 : OnRange incrementCheck 8 12 := fun _ => allFrom_sound (a:=8) (len:=4) (by decide +kernel)
private theorem checkIncrement12 : OnRange incrementCheck 12 16 := fun _ => allFrom_sound (a:=12) (len:=4) (by decide +kernel)
private theorem checkIncrement16 : OnRange incrementCheck 16 20 := fun _ => allFrom_sound (a:=16) (len:=4) (by decide +kernel)
private theorem checkIncrement20 : OnRange incrementCheck 20 24 := fun _ => allFrom_sound (a:=20) (len:=4) (by decide +kernel)
private theorem checkIncrement24 : OnRange incrementCheck 24 28 := fun _ => allFrom_sound (a:=24) (len:=4) (by decide +kernel)
private theorem checkIncrement28 : OnRange incrementCheck 28 32 := fun _ => allFrom_sound (a:=28) (len:=4) (by decide +kernel)
private theorem checkIncrement32 : OnRange incrementCheck 32 36 := fun _ => allFrom_sound (a:=32) (len:=4) (by decide +kernel)
private theorem checkIncrement36 : OnRange incrementCheck 36 40 := fun _ => allFrom_sound (a:=36) (len:=4) (by decide +kernel)
private theorem checkIncrement40 : OnRange incrementCheck 40 44 := fun _ => allFrom_sound (a:=40) (len:=4) (by decide +kernel)
private theorem checkIncrement44 : OnRange incrementCheck 44 48 := fun _ => allFrom_sound (a:=44) (len:=4) (by decide +kernel)
private theorem checkIncrement48 : OnRange incrementCheck 48 52 := fun _ => allFrom_sound (a:=48) (len:=4) (by decide +kernel)
private theorem checkIncrement52 : OnRange incrementCheck 52 56 := fun _ => allFrom_sound (a:=52) (len:=4) (by decide +kernel)
private theorem checkIncrement56 : OnRange incrementCheck 56 60 := fun _ => allFrom_sound (a:=56) (len:=4) (by decide +kernel)
private theorem checkIncrement60 : OnRange incrementCheck 60 64 := fun _ => allFrom_sound (a:=60) (len:=4) (by decide +kernel)
private theorem checkIncrement64 : OnRange incrementCheck 64 68 := fun _ => allFrom_sound (a:=64) (len:=4) (by decide +kernel)
private theorem checkIncrement68 : OnRange incrementCheck 68 72 := fun _ => allFrom_sound (a:=68) (len:=4) (by decide +kernel)
private theorem checkIncrement72 : OnRange incrementCheck 72 76 := fun _ => allFrom_sound (a:=72) (len:=4) (by decide +kernel)
private theorem checkIncrement76 : OnRange incrementCheck 76 80 := fun _ => allFrom_sound (a:=76) (len:=4) (by decide +kernel)
private theorem checkIncrement80 : OnRange incrementCheck 80 84 := fun _ => allFrom_sound (a:=80) (len:=4) (by decide +kernel)
private theorem checkIncrement84 : OnRange incrementCheck 84 85 := fun _ => allFrom_sound (a:=84) (len:=1) (by decide +kernel)
theorem incrementAll : OnRange incrementCheck 0 85 := (joinRange (joinRange (joinRange (joinRange checkIncrement0 checkIncrement4) (joinRange checkIncrement8 (joinRange checkIncrement12 checkIncrement16))) (joinRange (joinRange checkIncrement20 (joinRange checkIncrement24 checkIncrement28)) (joinRange checkIncrement32 (joinRange checkIncrement36 checkIncrement40)))) (joinRange (joinRange (joinRange checkIncrement44 checkIncrement48) (joinRange checkIncrement52 (joinRange checkIncrement56 checkIncrement60))) (joinRange (joinRange checkIncrement64 (joinRange checkIncrement68 checkIncrement72)) (joinRange checkIncrement76 (joinRange checkIncrement80 checkIncrement84)))))
end OMA.A079411.Compact

namespace OMA.A079411.Compact

open _root_.A079411

private theorem alpha_mesh : (73205080:ℝ) ≤ 100000000*alpha ∧ 100000000*alpha ≤ 73205081 := by
  have hl : (173205080 / 100000000 : ℝ) ≤ Real.sqrt 3 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hu : Real.sqrt 3 ≤ (173205081 / 100000000 : ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  unfold alpha; constructor <;> linarith

theorem mesh_bases
    (fa : ∀ n ≤ 1000004, fval n = f n)
    (ep : ∀ n ≤ 8192, value lword n = (envelope f n).1 ∧ value uword n = (envelope f n).2)
    (ob : OnRange originCheck 0 78) (eb : OnRange incrementCheck 0 85) :
    originBase ∧ incrementBase := by
  have lip (x h : ℕ) : inc f x h ≤ h := by unfold inc; have := interval_f x h; omega
  have env (n : ℕ) (hn : n ≤ 200000) :
      lval n = (envelope f n).1 ∧ uval n = (envelope f n).2 := by
    have e := levels_correct f_zero f_one monotone_f lip fa ep 5 n (by omega) hn
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  have flo (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 600004) : fval i ≤ fval j := by
    rw [fa i (by omega), fa j (by omega)]; exact monotone_f hij
  have lm : Monotone (fun n => (envelope f n).1) :=
    monotone_nat_of_le_succ (fun n => (envelope_steps f_zero f_one monotone_f lip n).1)
  have um : Monotone (fun n => (envelope f n).2) :=
    monotone_nat_of_le_succ (fun n => (envelope_steps f_zero f_one monotone_f lip n).2.1)
  have ml (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 200000) : lval i ≤ lval j := by
    rw [(env i (by omega)).1, (env j hj).1]; exact lm hij
  have mu (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 200000) : uval i ≤ uval j := by
    rw [(env i (by omega)).2, (env j hj).2]; exact um hij
  constructor
  · intro n hn hN
    have H := mesh_all (alpha := alpha) (words := originMesh) (t := n) (v := fval n)
      alpha_mesh.1 alpha_mesh.2 (by decide : 0 < 125) flo flo (fun k hk => ob k (by omega) hk)
      (by exact hn) (by exact Nat.lt_succ_of_le hN) le_rfl le_rfl
    rw [fa n (by omega)] at H
    convert H using 1 <;> norm_num [err, exponent]
  · intro h hh x
    have htab := envelopeTable_bounds f_zero f_one monotone_f lip recurrence h h le_rfl x
    rw [tableValue_of_le f le_rfl] at htab
    have hA := (env h hh).1
    have hB := (env h hh).2
    have H := mesh_all (alpha := alpha) (words := incrementMesh) (t := h) (v := inc f x h)
      alpha_mesh.1 alpha_mesh.2 (by decide : 0 < 2) ml mu (fun k hk => eb k (by omega) hk)
      (Nat.zero_le h) (Nat.lt_succ_of_le hh) (hA ▸ htab.1) (hB ▸ htab.2)
    have hd : ((inc f x h : ℕ) : ℝ) = (f (x+h) : ℝ) - f x := by
      simp [inc, Nat.cast_sub (monotone_f (show x ≤ x+h by omega))]
    change |(f (x+h):ℝ) - alpha*(x+h:ℕ) - ((f x:ℝ)-alpha*x)| ≤ _
    rw [show (f (x+h):ℝ) - alpha*(x+h:ℕ) - ((f x:ℝ)-alpha*x) = (inc f x h:ℝ)-alpha*h
      by rw [hd, Nat.cast_add]; ring]
    simpa [exponent] using H

end OMA.A079411.Compact

namespace OMA.A079411.Compact

open _root_.A079411

theorem allFiniteBounds : originBase ∧ incrementBase := by
  have fa := fval_agrees f_zero f_one f_le recurrence
  have lip (x h : ℕ) : inc f x h ≤ h := by unfold inc; have := interval_f x h; omega
  have ep : ∀ n ≤ 8192, value lword n = (envelope f n).1 ∧ value uword n = (envelope f n).2 := by
    apply certified_envelopes f_zero f_one monotone_f lip
    · intro n hn; exact fa n (by omega)
    · intro k hk; exact smallEnvelopeAll k (Nat.zero_le k) (by omega)
  exact mesh_bases fa ep originAll incrementAll

end OMA.A079411.Compact
end

-- Contradiction
section
open MeasureTheory Set
namespace A079411
open OMA.A079411.CenterCert KernelNodes

theorem contradiction_of_blocks (C : ℝ) (logBound : ∀ n : ℕ, 2 ≤ n → |err n / Real.log n| ≤ C)
    (s : Fin 3 → ℂ)
    (root : ∀ i, 1+(alpha:ℂ)*(2:ℂ)^(-s i)+((alpha/2:ℝ):ℂ)^(s i)=0)
    (near : ∀ i, ‖s i-compactCenter i‖ ≤ 1/100000)
    (windowBound : ∀ i, ‖normalizedWindow (s i) -
        (∑ k ∈ Finset.range 311, realBlock i (binRow k).left (binRow k).right (binRow k).totals.atIndex)‖ ≤ 8/10) : False := by
  have rb (i : Fin 3) : 1/2 ≤ (s i).re := by
    have h := (Complex.abs_re_le_norm (s i-compactCenter i)).trans (near i)
    rw [Complex.sub_re] at h
    linarith [(abs_le.mp h).1,center_re_bound i]
  obtain ⟨b,t⟩ := OMA.A079411.Compact.allFiniteBounds
  have ub := integral_tail_upper b t s near rb
  rw [←functional_eq b t s rb C logBound root] at ub
  let M := fun i => ∑ k ∈ Finset.range 311, realBlock i (binRow k).left (binRow k).right (binRow k).totals.atIndex
  have weight (i : Fin 3) : ‖cfun i‖ ≤ (entry (1/100,2/100,1/100) i : ℝ) := by
    have q := Complex.sq_norm (cfun i)
    fin_cases i <;> norm_num [cfun,coeff,entry,Complex.normSq_apply] at q ⊢ <;> nlinarith
  have hnorm : |functional s - (∑ i, cfun i*M i).re| ≤ 32/1000 := by
    simp only [functional,←Complex.sub_re,←Finset.sum_sub_distrib,←mul_sub]
    apply (Complex.abs_re_le_norm _).trans
    apply (norm_sum_le _ _).trans
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => show
      ‖cfun i*(normalizedWindow (s i)-M i)‖ ≤ (entry (1/100,2/100,1/100) i : ℝ)*(8/10) by
        rw [norm_mul]
        exact mul_le_mul (weight i) (windowBound i) (norm_nonneg _) (by fin_cases i <;> norm_num [entry]))
    apply h.trans
    norm_num [Fin.sum_univ_three,entry]
  have lower : 99995/100000 ≤ (∑ i, cfun i*M i).re := signal_lower_complex
  linarith [(abs_le.mp ub).2,(abs_le.mp hnorm).1]

end A079411
end

-- CubicWeight
section
open MeasureTheory Set
namespace A079411

noncomputable def binPower (w : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (w*(Real.log (1-u):ℂ))
noncomputable def binCubic (w : ℂ) (t : ℂ) : ℂ :=
  1+w*t+w*(w+1)*t^2/2+w*(w+1)*(w+2)*t^3/6
noncomputable def binFourth (w : ℂ) : ℂ := w*(w+1)*(w+2)*(w+3)

private theorem power_deriv (w : ℂ) {u : ℝ} (hu : u < 1) :
    HasDerivAt (binPower w) (binPower w u * (-w/(1-(u:ℂ)))) u := by
  have d := ((hasDerivAt_id u).const_sub (1:ℝ)).log (by dsimp; linarith)
  have h := (d.ofReal_comp.const_mul w).cexp
  convert h using 1 <;> first | rfl | (simp [binPower,id]; ring)

private theorem cubic_deriv (w : ℂ) (u : ℝ) :
    HasDerivAt (fun x : ℝ => binCubic w (x:ℂ))
      (w+w*(w+1)*(u:ℂ)+w*(w+1)*(w+2)*(u:ℂ)^2/2) u := by
  have h := (hasDerivAt_id u).ofReal_comp
  have h1 := (hasDerivAt_const u (1:ℂ)).add (h.const_mul w)
  have h2 := h1.add (((h.pow 2).const_mul (w*(w+1))).div_const 2)
  have h3 := h2.add (((h.pow 3).const_mul (w*(w+1)*(w+2))).div_const 6)
  convert h3 using 1 <;> first | rfl | (norm_num [binCubic,id]; ring)

private theorem power_sub_one (w : ℂ) {u : ℝ} (hu : u < 1) :
    binPower (w-1) u = binPower w u/(1-(u:ℂ)) := by
  simp only [binPower,sub_mul,one_mul,Complex.exp_sub]
  rw [←Complex.ofReal_exp,Real.exp_log (by linarith)]
  push_cast; rfl

private theorem cumul_deriv (w : ℂ) {u : ℝ} (hu : u < 1) :
    HasDerivAt (fun x : ℝ => binPower w x * binCubic w (x:ℂ))
      (-binFourth w /6*(u:ℂ)^3*binPower (w-1) u) u := by
  have d := (power_deriv w hu).mul (cubic_deriv w u)
  rw [power_sub_one w hu]
  convert d using 1 <;> try rfl
  have hn : 1-(u:ℂ) ≠ 0 := by exact_mod_cast (show 1-u ≠ 0 by linarith)
  simp only [binFourth,binCubic]; field_simp [hn]; ring

private theorem binPower_norm (w : ℂ) (u : ℝ) : ‖binPower w u‖ = Real.exp (w.re*Real.log (1-u)) := by
  simp [binPower, Complex.norm_exp,Complex.mul_re]

theorem cubic_weight_remainder {w : ℂ} (hw : 1 ≤ w.re) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ‖binPower (-w) t - binCubic w (t:ℂ)‖ ≤
      ‖binPower (-w) t‖ * (‖binFourth w‖/24*t^4) := by
  let d (u : ℝ) : ℂ := -binFourth w/6*(u:ℂ)^3*binPower (w-1) u
  have hc : ContinuousOn d (Icc 0 t) := by
    apply continuousOn_of_forall_continuousAt; intro u hu
    exact (((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 3))).mul
      (power_deriv (w-1) (hu.2.trans_lt ht')).continuousAt)
  have integ : (∫ u in 0..t, d u) = binPower w t * binCubic w (t:ℂ)-1 := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => binPower w x*binCubic w (x:ℂ)) (f' := d)
      (fun u hu => cumul_deriv w ((uIcc_of_le ht ▸ hu).2.trans_lt ht'))
      (hc.mono (by rw [uIcc_of_le ht])).intervalIntegrable
    simpa [binPower,binCubic] using H
  have env (u : ℝ) (hu : u ∈ Ioc 0 t) : ‖d u‖ ≤ ‖binFourth w‖/6*u^3 := by
    have hc' : ‖binPower (w-1) u‖ ≤ 1 := by
      rw [binPower_norm,Real.exp_le_one_iff]
      simp only [Complex.sub_re,Complex.one_re]
      apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
      exact Real.log_nonpos (by linarith [hu.2]) (by linarith [hu.1])
    simpa only [d,norm_mul,norm_div,norm_neg,norm_pow,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hu.1.le,mul_one] using
      mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ ‖-binFourth w/6*(u:ℂ)^3‖)
  have hb := intervalIntegral.norm_integral_le_of_norm_le ht (Filter.Eventually.of_forall env)
    (Continuous.intervalIntegrable (μ := volume) (u := fun u : ℝ => ‖binFourth w‖/6*u^3) (by fun_prop) 0 t)
  rw [integ,intervalIntegral.integral_const_mul,integral_pow] at hb
  norm_num at hb
  have he : binPower (-w) t * binPower w t = 1 := by
    simp [binPower,←Complex.exp_add,←add_mul]
  have ident : binPower (-w) t-binCubic w (t:ℂ) =
      -binPower (-w) t*(binPower w t*binCubic w (t:ℂ)-1) := by
    linear_combination (norm := ring) binCubic w (t:ℂ)*he
  rw [ident,norm_mul,norm_neg]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact hb.trans_eq (by ring)

end A079411
end

-- WindowWeight
section
open MeasureTheory Set
namespace A079411

noncomputable def windowWeight (s : ℂ) (k x : ℝ) : ℂ :=
  Complex.exp (s*((Real.log k-Real.log x:ℝ):ℂ))/(x:ℂ)

theorem windowWeight_eq (s : ℂ) {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    windowWeight s k x = (k:ℂ)^s * (x:ℂ)^(-s-1) := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hkn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Complex.cpow_sub _ _ hn, Complex.cpow_one,
    Complex.cpow_def_of_ne_zero hn,Complex.cpow_def_of_ne_zero hkn,
    ←Complex.ofReal_log hx.le,←Complex.ofReal_log hk.le]
  simp only [windowWeight,←mul_div_assoc,←Complex.exp_add]
  push_cast; congr 2; ring

private theorem phase_norm {s : ℂ} (hs : 0 ≤ s.re) {r : ℝ} (hr : r ≤ 0) :
    ‖Complex.exp (s*(r:ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa [Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos hs hr

private theorem exp_lip {x y : ℂ} (hx : x.re ≤ 0) (hy : y.re ≤ 0) :
    ‖Complex.exp x-Complex.exp y‖ ≤ ‖x-y‖ := by
  have h := (convex_halfSpace_re_le 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.exp) (C := 1)
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by rwa [Complex.norm_exp,Real.exp_le_one_iff]) hy hx
  simpa using h

theorem windowWeight_norm {s : ℂ} (hs : 0 ≤ s.re) {k x : ℝ}
    (hk : 1/3 ≤ k) (hkx : k ≤ x) : ‖windowWeight s k x‖ ≤ 3 := by
  have hk' : 0 < k := by linarith
  have hx : 0 < x := hk'.trans_le hkx
  rw [windowWeight,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,div_le_iff₀ hx]
  exact (phase_norm hs (sub_nonpos.mpr (Real.log_le_log hk' hkx))).trans (by linarith)

theorem windowWeight_near_root {s z : ℂ} (hs : 0 ≤ s.re) (hz : 0 ≤ z.re)
    {k x : ℝ} (hk : 1/3 ≤ k) (hkx : k ≤ x) (hx1 : x ≤ 1) (hlog : -Real.log k ≤ 11/10) :
    ‖windowWeight s k x-windowWeight z k x‖ ≤ (33/10)*‖s-z‖ := by
  have hk' : 0 < k := by linarith
  have hx : 0 < x := hk'.trans_le hkx
  let L := Real.log k-Real.log x
  have hL : L ≤ 0 := sub_nonpos.mpr (Real.log_le_log hk' hkx)
  have lower : |L| ≤ 11/10 := by
    rw [abs_of_nonpos hL]
    dsimp [L]; linarith [Real.log_nonpos hx.le hx1]
  have le0 (v : ℂ) (h : 0 ≤ v.re) : (v*(L:ℂ)).re ≤ 0 := by
    simpa [Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos h hL
  change ‖Complex.exp (s*(L:ℂ))/(x:ℂ) - Complex.exp (z*(L:ℂ))/(x:ℂ)‖ ≤ _
  rw [←sub_div, norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,div_le_iff₀ hx]
  apply (exp_lip (le0 s hs) (le0 z hz)).trans
  rw [←sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_left lower (norm_nonneg (s-z))
  nlinarith [mul_nonneg (norm_nonneg (s-z)) (show 0 ≤ x-1/3 by linarith)]

theorem windowWeight_deriv (s : ℂ) (k : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (windowWeight s k) (-(s+1)*windowWeight s k x/(x:ℂ)) x := by
  have d := (((Real.hasDerivAt_log hx.ne').const_sub (Real.log k)).ofReal_comp.const_mul s).cexp
  have e := d.div ((hasDerivAt_id x).ofReal_comp) (by exact_mod_cast hx.ne')
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  convert e using 1 <;> first | rfl | (simp [windowWeight,id]; field_simp [hn]; ring)

theorem windowWeight_lip {s : ℂ} (hs : 0 ≤ s.re) (hn : ‖s+1‖ ≤ 61) {k x y : ℝ}
    (hk : 1/3 ≤ k) (hx : k ≤ x) (hy : k ≤ y) :
    ‖windowWeight s k x-windowWeight s k y‖ ≤ 549*|x-y| := by
  have d (t : ℝ) (ht : k ≤ t) := windowWeight_deriv s k (show 0<t by linarith)
  have b (t : ℝ) (ht : k ≤ t) : ‖-(s+1)*windowWeight s k t/(t:ℂ)‖ ≤ 549 := by
    rw [norm_div,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<t),
      div_le_iff₀ (by linarith)]
    exact (mul_le_mul hn (windowWeight_norm hs hk ht) (norm_nonneg _) (by norm_num)).trans (by linarith)
  simpa [Real.norm_eq_abs] using (convex_Ici k).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (d t ht).hasDerivWithinAt) b hy hx

end A079411
end

-- CellQuadrature
section
open MeasureTheory Set
namespace A079411

theorem interpolate_cell_scaled (e : ℕ → ℝ) (n : ℕ) {N x : ℝ} (hN : 0 < N)
    (hx : x ∈ Icc ((n:ℝ)/N) (((n:ℝ)+1)/N)) :
    interpolate e (N*x) = e n + (e (n+1)-e n)*(N*x-n) := by
  have h₁ := (div_le_iff₀ hN).mp hx.1
  have h₂ := (le_div_iff₀ hN).mp hx.2
  have h := affine_cell e n (N*x-n) (by nlinarith) (by nlinarith)
  rw [show (n:ℝ)+(N*x-n)=N*x by ring] at h
  rw [h]; ring

theorem interp_cell_integral (e : ℕ → ℝ) (n : ℕ) {N : ℝ} (hN : 0 < N) :
    (∫ x in ((n:ℝ)/N)..(((n:ℝ)+1)/N), interpolate e (N*x)) = (e n+e (n+1))/(2*N) := by
  have ha : (n:ℝ)/N ≤ ((n:ℝ)+1)/N := by gcongr; linarith
  rw [intervalIntegral.integral_congr (fun x hx => interpolate_cell_scaled e n hN ((uIcc_of_le ha) ▸ hx))]
  let g (x : ℝ) := e n+(e (n+1)-e n)*(N*x-n)
  let G (x : ℝ) := e n*x+(e (n+1)-e n)*(N*x^2/2-n*x)
  have hd (x : ℝ) : HasDerivAt G (g x) x := by
    have h := hasDerivAt_id x
    convert (h.const_mul (e n)).add (((((h.pow 2).const_mul N).div_const 2).sub
      (h.const_mul (n:ℝ))).const_mul (e (n+1)-e n)) using 1 <;> first | rfl | (dsimp [G,g,id]; ring)
  have hc : Continuous g := by dsimp [g]; fun_prop
  change (∫ x in _.._, g x) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  dsimp [G]; field_simp [hN.ne']; ring

theorem local_quadrature (e : ℕ → ℝ) (n : ℕ) {N k E δ : ℝ} {s A : ℂ}
    (hN : 0 < N) (hk : 1/3 ≤ k) (hkx : k ≤ (n:ℝ)/N)
    (hs : 0 ≤ s.re) (hn : ‖s+1‖ ≤ 61)
    (he : ∀ x ∈ Icc ((n:ℝ)/N) (((n:ℝ)+1)/N), |interpolate e (N*x)| ≤ E)
    (approx : ‖windowWeight s k ((n:ℝ)/N)-A‖ ≤ δ) :
    ‖(∫ x in ((n:ℝ)/N)..(((n:ℝ)+1)/N), (interpolate e (N*x):ℂ)*windowWeight s k x)-
        (((e n+e (n+1))/(2*N):ℝ):ℂ)*A‖ ≤ E*(549/N+δ)/N := by
  let a := (n:ℝ)/N
  let b := ((n:ℝ)+1)/N
  have ha : a ≤ b := by dsimp [a,b]; gcongr; linarith
  have step : b-a=1/N := by dsimp [a,b]; ring
  have hc : ContinuousOn (fun x : ℝ => (interpolate e (N*x):ℂ)) (Icc a b) := by
    have h : Continuous (fun x : ℝ => ((e n + (e (n+1)-e n)*(N*x-n):ℝ):ℂ)) := by fun_prop
    exact h.continuousOn.congr (fun x hx => by rw [interpolate_cell_scaled e n hN hx])
  have hw : ContinuousOn (windowWeight s k) (Icc a b) := by
    intro x hx
    have hp : 0 < x := by have := hx.1; linarith
    exact (windowWeight_deriv s k hp).continuousAt.continuousWithinAt
  have hi := ((hc.mul hw).mono (by rw [uIcc_of_le ha])).intervalIntegrable (μ := volume)
  have hi' := ((hc.mul (continuousOn_const (c := A))).mono (by rw [uIcc_of_le ha])).intervalIntegrable (μ := volume)
  have avg : (((e n+e (n+1))/(2*N):ℝ):ℂ)*A =
      ∫ x in a..b, (interpolate e (N*x):ℂ)*A := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,interp_cell_integral e n hN]
  change IntervalIntegrable (fun x => (interpolate e (N*x):ℂ)*windowWeight s k x) volume a b at hi
  change IntervalIntegrable (fun x => (interpolate e (N*x):ℂ)*A) volume a b at hi'
  rw [avg,←intervalIntegral.integral_sub hi hi']
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x =>
      (interpolate e (N*x):ℂ)*windowWeight s k x-(interpolate e (N*x):ℂ)*A) (a := a) (b := b) (C := E*(549/N+δ)) (by
    intro x hx
    rw [uIoc_of_le ha] at hx
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul (he x ⟨hx.1.le,hx.2⟩) _ (norm_nonneg _) ((abs_nonneg _).trans (he a ⟨le_rfl,ha⟩))
    apply (OMA.A079411.CenterCert.tri _ (windowWeight s k a) _).trans
    have hl := windowWeight_lip hs hn hk (hkx.trans hx.1.le) hkx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)] at hl
    have hstep : x-a ≤ 1/N := by linarith [hx.2]
    change ‖windowWeight s k x-windowWeight s k a‖ ≤ 549*(x-a) at hl
    change ‖windowWeight s k a-A‖ ≤ δ at approx
    apply add_le_add _ approx
    exact hl.trans ((mul_le_mul_of_nonneg_left hstep (by norm_num : (0:ℝ)≤549)).trans_eq (by ring)))
  simpa [step,abs_of_pos hN,div_eq_mul_inv] using hb

end A079411
end

-- CubicWindow
section
open MeasureTheory Set
namespace A079411

theorem window_factor (s : ℂ) {k b u : ℝ} (hb : 0 < b) (hu : u < 1) :
    windowWeight s k (b*(1-u)) = windowWeight s k b * binPower (-(s+1)) u := by
  have h := sub_pos.mpr hu
  have a : binPower (-(s+1)) u = Complex.exp (-s*(Real.log (1-u):ℂ))/((1-u:ℝ):ℂ) := by
    rw [binPower,show -(s+1)*(Real.log (1-u):ℂ)=(-s*(Real.log (1-u):ℂ))-(Real.log (1-u):ℂ) by ring,
      Complex.exp_sub,←Complex.ofReal_exp,Real.exp_log h]
  rw [a]
  simp only [windowWeight,Real.log_mul hb.ne' h.ne',Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add]
  rw [show s*((Real.log k:ℂ)-((Real.log b:ℂ)+(Real.log (1-u):ℂ)))=
      s*((Real.log k:ℂ)-(Real.log b:ℂ))+(-s*(Real.log (1-u):ℂ)) by ring,Complex.exp_add]
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

private theorem short_power_bound {w : ℂ} (hw : w.re ≤ 2) {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 7/1250) :
    ‖binPower (-w) u‖ ≤ 102/100 := by
  have hu : 0 < 1-u := by linarith
  have hL : Real.log (1-u) ≤ 0 := Real.log_nonpos hu.le (by linarith)
  rw [binPower,Complex.norm_exp]
  have e : ((-w)*(Real.log (1-u):ℂ)).re ≤ -(2*Real.log (1-u)) := by
    simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw) (neg_nonneg.mpr hL)]
  apply (Real.exp_le_exp.mpr e).trans
  rw [Real.exp_neg, show (2:ℝ)*Real.log (1-u)=(↑(2:ℕ):ℝ)*Real.log (1-u) by norm_num,Real.exp_nat_mul,Real.exp_log hu]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg (show 0 ≤ 7/1250-u by linarith) (show 0 ≤ (1-u)+(1-7/1250) by linarith)]

private theorem fourth_bound {w : ℂ} (hw : ‖w‖ ≤ 61) : ‖binFourth w‖ ≤ 64^4 := by
  have c (j : ℕ) (hj : j ≤ 3) : ‖w+(j:ℂ)‖ ≤ 64 := by
    have h := norm_add_le w (j:ℂ)
    rw [Complex.norm_natCast] at h
    have : (j:ℝ) ≤ 3 := by exact_mod_cast hj
    linarith
  simp only [binFourth,norm_mul]
  have h1 := c 1 (by decide)
  have h2 := c 2 (by decide)
  have h3 := c 3 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h1 h2 h3
  rw [show (64:ℝ)^4=64*64*64*64 by norm_num]
  gcongr <;> first | linarith | assumption

theorem window_cubic_freeze {s : ℂ} (hs : 0 ≤ s.re) (hs' : s.re ≤ 1)
    (hn : ‖s+1‖ ≤ 61) {k b u : ℝ} (hk : 1/3 ≤ k) (hkb : k ≤ b)
    (hu : 0 ≤ u) (hu' : u ≤ 7/1250) :
    ‖windowWeight s k (b*(1-u))-windowWeight s k b*binCubic (s+1) (u:ℂ)‖ ≤ 22/10000 := by
  have ht : u<1 := by linarith
  rw [window_factor s (show 0<b by linarith) ht,←mul_sub,norm_mul]
  have ha := windowWeight_norm hs hk hkb
  have hb := cubic_weight_remainder (w := s+1) (by simp; assumption) hu ht
  have hp := short_power_bound (w := s+1) (by simp; linarith) hu hu'
  have hu4 : u^4 ≤ (7/1250:ℝ)^4 := pow_le_pow_left₀ hu hu' 4
  have h := mul_le_mul ha hb (norm_nonneg _) (by norm_num)
  apply h.trans
  have cap := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (fourth_bound hn) (by norm_num : (0:ℝ)≤24)) (pow_nonneg hu 4)
  have cap' := mul_le_mul_of_nonneg_left hu4 (by norm_num : (0:ℝ) ≤ 64^4/24)
  have hh := mul_le_mul hp (cap.trans cap') (by positivity) (by norm_num)
  linarith

end A079411
end

-- ShortWindow
section
open MeasureTheory Set
namespace A079411

noncomputable def sampleWeight (z : ℂ) (k : ℝ) (n B : ℕ) : ℂ :=
  windowWeight z k ((B:ℝ)/1000000) * binCubic (z+1) (((B-n:ℕ):ℂ)/(B:ℂ))
noncomputable def cellMean (n : ℕ) : ℂ := (((err n+err (n+1))/(2*1000000):ℝ):ℂ)

theorem sample_accuracy {s z : ℂ} {k : ℝ} {n B : ℕ}
    (hs : 0 ≤ s.re) (hz : 0 ≤ z.re) (hz' : z.re ≤ 1) (hzn : ‖z+1‖ ≤ 61)
    (near : ‖s-z‖ ≤ 1/100000) (hk : 1/3 ≤ k) (hlog : -Real.log k ≤ 11/10)
    (hkn : k ≤ (n:ℝ)/1000000) (hnB : n ≤ B) (hlo : 366026 ≤ B) (hhi : B ≤ 1000000)
    (hgap : B-n ≤ 2048) :
    ‖windowWeight s k ((n:ℝ)/1000000)-sampleWeight z k n B‖ ≤ 23/10000 := by
  let b : ℝ := (B:ℝ)/1000000
  let u : ℝ := ((B-n:ℕ):ℝ)/B
  have hn' : (n:ℝ) ≤ B := by exact_mod_cast hnB
  have hB : (366026:ℝ) ≤ B := by exact_mod_cast hlo
  have hB' : (B:ℝ) ≤ 1000000 := by exact_mod_cast hhi
  have hg : ((B-n:ℕ):ℝ) ≤ 2048 := by exact_mod_cast hgap
  have hBp : 0 < (B:ℝ) := by linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u ≤ 7/1250 := by dsimp [u]; apply (div_le_iff₀ hBp).2; linarith
  have e : b*(1-u)=(n:ℝ)/1000000 := by dsimp [b,u]; rw [Nat.cast_sub hnB]; field_simp; ring
  have cub := window_cubic_freeze hz hz' hzn hk (show k ≤ b by dsimp [b]; linarith) hu hu'
  rw [e] at cub
  have eq : ((u:ℝ):ℂ) = ((B-n:ℕ):ℂ)/(B:ℂ) := by dsimp [u]; push_cast; rfl
  rw [eq] at cub
  have pert := windowWeight_near_root hs hz hk hkn (by linarith) hlog
  have tr := OMA.A079411.CenterCert.tri (windowWeight s k ((n:ℝ)/1000000))
    (windowWeight z k ((n:ℝ)/1000000)) (sampleWeight z k n B)
  change ‖windowWeight z k ((n:ℝ)/1000000)-sampleWeight z k n B‖ ≤ _ at cub
  linarith

private theorem discrepancy_cap (base : originBase) {x : ℝ} (hlo : 36/100 ≤ x) (hhi : x ≤ 1) :
    |interpolate err (1000000*x)| ≤ 240 := by
  have h := real_origin base (1000000*x) (by linarith)
  have p : (0:ℝ) ≤ exponent := by norm_num [exponent]
  have h0 : 0 ≤ 1000000*x := by linarith
  have h2 := Real.rpow_le_rpow h0 (show 1000000*x ≤ 1000000 by linarith) p
  have hp := upper_rational_power 1000000 7500 (by norm_num) (by norm_num) (by norm_num)
  linarith

private theorem window_integrable (base : originBase) (s : ℂ) {k a b : ℝ} (hs : 0 ≤ s.re)
    (hk : 36/100 ≤ k) (hka : k ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun x : ℝ => (interpolate err (1000000*x):ℂ)*windowWeight s k x) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
  apply Measure.integrableOn_of_bounded (measure_Ioc_lt_top.ne) (M := 720)
  · apply Measurable.aestronglyMeasurable
    have hm : Measurable (fun x : ℝ => (interpolate err (1000000*x):ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((measurable_interpolate err).comp (measurable_const.mul measurable_id))
    apply hm.mul; unfold windowWeight; fun_prop
  · rw [ae_restrict_iff' measurableSet_Ioc]
    apply Filter.Eventually.of_forall
    intro x hx; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h := discrepancy_cap base (hk.trans (hka.trans hx.1.le)) (hx.2.trans hb)
    exact (mul_le_mul h (windowWeight_norm hs (by linarith : 1/3 ≤ k) (hka.trans hx.1.le)) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem short_window (base : originBase) {s z : ℂ} {k : ℝ} {L : ℕ} (B : ℕ → ℕ)
    (hs : 0 ≤ s.re) (hsn : ‖s+1‖ ≤ 61) (hz : 0 ≤ z.re) (hz' : z.re ≤ 1) (hzn : ‖z+1‖ ≤ 61)
    (near : ‖s-z‖ ≤ 1/100000) (hk : 36/100 ≤ k) (hlog : -Real.log k ≤ 11/10)
    (hL : L ≤ 1000000) (hkl : k ≤ (L:ℝ)/1000000) (hclip : (L:ℝ)/1000000-k ≤ 1/1000000)
    (hB : ∀ n ∈ Finset.Ico L 1000000, n ≤ B n ∧ 366026 ≤ B n ∧ B n ≤ 1000000 ∧ B n-n ≤ 2048) :
    ‖(∫ x in k..1, (interpolate err (1000000*x):ℂ)*windowWeight s k x) -
      ∑ n ∈ Finset.Ico L 1000000, cellMean n * sampleWeight z k n (B n)‖ ≤ 44/100 := by
  let grid (n : ℕ) : ℝ := (n:ℝ)/1000000
  let F (x : ℝ) := (interpolate err (1000000*x):ℂ)*windowWeight s k x
  let A (n : ℕ) := cellMean n * sampleWeight z k n (B n)
  have hα : 1/3 ≤ k := by linarith
  have mono (m n : ℕ) (h : m ≤ n) : grid m ≤ grid n := by dsimp [grid]; gcongr
  have last : grid 1000000 = 1 := by norm_num [grid]
  have h₁ : grid L ≤ 1 := (mono _ _ hL).trans_eq last
  have hi := window_integrable base s hs hk (a := k) le_rfl hkl h₁
  have clip : ‖∫ x in k..grid L, F x‖ ≤ 720/1000000 := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 720) _).trans
    · rw [abs_of_nonneg (sub_nonneg.mpr hkl)]; linarith
    · intro x hx
      rw [uIoc_of_le hkl] at hx
      dsimp only [F]; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_mul (discrepancy_cap base (hk.trans hx.1.le) (hx.2.trans h₁))
        (windowWeight_norm hs hα hx.1.le) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have wi (n : ℕ) (hn : n ∈ Finset.Ico L 1000000) : IntervalIntegrable F volume (grid n) (grid (n+1)) := by
    have hn' := Finset.mem_Ico.mp hn
    exact window_integrable base s hs hk (hkl.trans (mono _ _ hn'.1)) (mono _ _ (by omega))
      ((mono _ _ (by omega : n+1 ≤ 1000000)).trans_eq last)
  have split := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := grid) hL (fun n hn => wi n (Finset.mem_Ico.mpr hn))
  rw [last] at split
  have each (n : ℕ) (hn : n ∈ Finset.Ico L 1000000) :
      ‖(∫ x in grid n..grid (n+1), F x)-A n‖ ≤ 240*(549/1000000+23/10000)/1000000 := by
    obtain ⟨hB1,hB2,hB3,hB4⟩ := hB n hn
    obtain ⟨hn1,hn2⟩ := Finset.mem_Ico.mp hn
    have hkn := hkl.trans (mono _ _ hn1)
    have hbb := (mono _ _ (by omega : n+1 ≤ 1000000)).trans_eq last
    have h := local_quadrature err n (N := 1000000) (by norm_num) hα hkn hs hsn
      (E := 240) (fun x hx => discrepancy_cap base (hk.trans (hkn.trans hx.1)) (hx.2.trans (by simpa [grid] using hbb)))
      (sample_accuracy hs hz hz' hzn near hα hlog hkn hB1 hB2 hB3 hB4)
    simpa [F,A,grid,cellMean] using h
  have qu := (norm_sum_le (Finset.Ico L 1000000) (fun n => (∫ x in grid n..grid (n+1), F x)-A n)).trans
    (Finset.sum_le_sum each)
  rw [Finset.sum_sub_distrib,split] at qu
  simp only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul] at qu
  have hcount : ((1000000 - L:ℕ):ℝ) ≤ 640000 := by
    rw [Nat.cast_sub hL]; push_cast; linarith
  have endI := window_integrable base s hs hk hkl h₁ (le_rfl : (1:ℝ) ≤ 1)
  change ‖(∫ x in k..1,F x)-∑ n ∈ Finset.Ico L 1000000,A n‖ ≤ _
  change IntervalIntegrable F volume k (grid L) at hi
  change IntervalIntegrable F volume (grid L) 1 at endI
  rw [←intervalIntegral.integral_add_adjacent_intervals hi endI]
  rw [add_sub_assoc]; exact (norm_add_le _ _).trans (by linarith)
end A079411
end

-- FiniteTiling
section
namespace OMA.A079411.CenterCert

theorem bin_shape (k : ℕ) (hk : k < 311) :
    366026 ≤ (binRow k).left ∧ (binRow k).left < (binRow k).right ∧
    (binRow k).right ≤ 1000000 ∧ (binRow k).right-(binRow k).left ≤ 2048 ∧
    (500000 ≤ (binRow k).left ↔ k < 245) ∧ ((binRow k).right ≤ 500000 ↔ 245 ≤ k) := by
  have h : ∀ j : Fin 311, 366026 ≤ (binRow j.val).left ∧
      (binRow j.val).left < (binRow j.val).right ∧ (binRow j.val).right ≤ 1000000 ∧
      (binRow j.val).right-(binRow j.val).left ≤ 2048 ∧
      (500000 ≤ (binRow j.val).left ↔ j.val < 245) ∧ ((binRow j.val).right ≤ 500000 ↔ 245 ≤ j.val) := by decide +kernel
  exact h ⟨k,hk⟩

theorem bin_adjacent (k : ℕ) (hk : k < 310) : (binRow (k+1)).right=(binRow k).left := by
  have h : ∀ j : Fin 310, (binRow (j.val+1)).right=(binRow j.val).left := by decide +kernel
  exact h ⟨k,hk⟩

theorem bin_endpoints : (binRow 0).right=1000000 ∧ (binRow 244).left=500000 ∧
    (binRow 310).left=366026 := by decide +kernel

private theorem telescoping {G : Type*} [AddCommGroup G] (F : ℕ → G) (n : ℕ) (hn : n < 311) :
    ∑ k ∈ Finset.range (n+1), (F (binRow k).right-F (binRow k).left) =
    F (binRow 0).right-F (binRow n).left := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (by omega),bin_adjacent n (by omega)]
    abel

theorem full_tiling {G : Type*} [AddCommGroup G] (F : ℕ → G) :
    ∑ k ∈ Finset.range 311, (F (binRow k).right-F (binRow k).left) = F 1000000-F 366026 := by
  simpa only [bin_endpoints.1,bin_endpoints.2.2] using telescoping F 310 (by decide)

theorem upper_tiling {G : Type*} [AddCommGroup G] (F : ℕ → G) :
    ∑ k ∈ Finset.range 245, (F (binRow k).right-F (binRow k).left) = F 1000000-F 500000 := by
  simpa only [bin_endpoints.1,bin_endpoints.2.1] using telescoping F 244 (by decide)

end OMA.A079411.CenterCert
end

-- FiniteCubicBridge
section
namespace OMA.A079411.CenterCert

theorem sum_risingQ (s : Pair) (t : ℂ) :
    ∑ j : Fin 4, val (risingQ s j)*t^j.val = _root_.A079411.binCubic (val s+1) t := by
  rw [Fin.sum_univ_four]
  simp only [val_rising_zero,val_rising_one,val_rising_two,val_rising_three]
  norm_num [_root_.A079411.binCubic];ring

theorem centered_cells (f : ℕ → ℕ) (s : Pair) (left B : ℕ) (h : left ≤ B) :
    realCenteredAvg s B (FiniteMoment.bin f left B) =
    ∑ n ∈ Finset.Ico left B, (((f n:ℂ)+(f (n+1):ℂ)-(alpha:ℂ)*(2*(n:ℂ)+1))/(2*1000000)) *
       _root_.A079411.binCubic (val s+1) (((B-n:ℕ):ℂ)/(B:ℂ)) := by
  unfold realCenteredAvg
  simp_rw [FiniteMoment.bin_correct f left B h]
  push_cast
  simp_rw [←sum_risingQ,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_sub_distrib,Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [div_pow]
  ring

end OMA.A079411.CenterCert
end

-- FiniteWindowBridge
section
namespace OMA.A079411.CenterCert

noncomputable def cubicWindowCoef (s : ℂ) (left B : ℕ) : ℂ :=
  (if 500000 ≤ left then (alpha:ℂ)*_root_.A079411.windowWeight s (1/2) (B/1000000) else 0)
    + _root_.A079411.windowWeight s (alpha/2) (B/1000000)

theorem realBlock_weight (i : Fin 3) (left B : ℕ) (hB : 0 < B) :
    realBlockCoef i left * realEndpoint i B = cubicWindowCoef (compactCenter i) left B := by
  have ha := alpha_bounds.1
  have hk : 0 < alpha/2 := by linarith
  have hB' : 0 < (B:ℝ)/1000000 := by positivity
  have ph (k : ℝ) (hk : 0 < k) : (k:ℂ)^(compactCenter i)=phase (Real.log k) (compactCenter i) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hk.ne'),←Complex.ofReal_log hk.le];rfl
  have hhalf : Real.log (1/2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  unfold realBlockCoef realEndpoint cubicWindowCoef
  rw [_root_.A079411.windowWeight_eq _ (by norm_num : (0:ℝ)<1/2) hB',
      _root_.A079411.windowWeight_eq _ hk hB',ph _ hk,ph (1/2) (by norm_num),hhalf]
  push_cast
  split_ifs <;> ring

theorem realBlock_cells (f : ℕ → ℕ) (i : Fin 3) (left B : ℕ) (h : left ≤ B) (hB : 0 < B) :
    realBlock i left B (FiniteMoment.bin f left B) =
    cubicWindowCoef (compactCenter i) left B *
      ∑ n ∈ Finset.Ico left B, (((f n:ℂ)+(f (n+1):ℂ)-(alpha:ℂ)*(2*(n:ℂ)+1))/(2*1000000)) *
       _root_.A079411.binCubic (compactCenter i+1) (((B-n:ℕ):ℂ)/(B:ℂ)) := by
  rw [realBlock,realBlock_weight _ _ _ hB,centered_cells f (compactCenterQ i) left B h, compactCenterQ_val]

end OMA.A079411.CenterCert
end

-- BinGrouping
section
open Finset
namespace A079411
open OMA.A079411.CenterCert

def cellRight (n : ℕ) : ℕ :=
  if 500000 ≤ n then 1000000 - ((999999-n)/2048)*2048
  else 500000-((499999-n)/2048)*2048

theorem cellRight_bounds {n : ℕ} (hn : 366026 ≤ n) (hn' : n < 1000000) :
    n ≤ cellRight n ∧ 366026 ≤ cellRight n ∧ cellRight n ≤ 1000000 ∧ cellRight n-n ≤ 2048 := by
  unfold cellRight; split <;> omega

private theorem right_mono (n m : ℕ) (hm : n ≤ m) (hM : m < 1000000) : cellRight n ≤ cellRight m := by
  unfold cellRight; split <;> split <;> omega

private theorem row_ends (k : ℕ) (hk : k < 311) :
    cellRight (binRow k).left = (binRow k).right ∧ cellRight ((binRow k).right-1) = (binRow k).right := by
  have H : ∀ j : Fin 311, cellRight (binRow j.val).left = (binRow j.val).right ∧
      cellRight ((binRow j.val).right-1) = (binRow j.val).right := by decide +kernel
  exact H ⟨k,hk⟩

theorem cellRight_row (k n : ℕ) (hk : k<311) (hn : n ∈ Ico (binRow k).left (binRow k).right) :
    cellRight n = (binRow k).right := by
  obtain ⟨hr,hr'⟩ := row_ends k hk
  obtain ⟨lo,hi⟩ := mem_Ico.mp hn
  have H := bin_shape k hk
  apply le_antisymm
  · exact (right_mono n _ (by omega) (by omega)).trans_eq hr'
  · exact hr.symm.le.trans (right_mono _ n lo (by omega))

private theorem tiling_Ico {G : Type*} [AddCommGroup G] (v : ℕ → G) (p : Bool) :
    (∑ k ∈ range (if p then 245 else 311), ∑ n ∈ Ico (binRow k).left (binRow k).right, v n) =
     ∑ n ∈ Ico (if p then 500000 else 366026) 1000000, v n := by
  let F (n : ℕ) := ∑ j ∈ range n, v j
  have h (m n : ℕ) (hm : m≤n) : ∑ j ∈ Ico m n, v j=F n-F m := by
    apply eq_sub_of_add_eq; rw [add_comm]; exact sum_range_add_sum_Ico v hm
  rw [h _ _ (by cases p <;> decide)]
  calc
    _ = ∑ k ∈ range (if p then 245 else 311), (F (binRow k).right-F (binRow k).left) := by
      apply sum_congr rfl; intro k hk
      apply h; apply (bin_shape k _).2.1.le
      have := mem_range.mp hk; cases p <;> simp_all <;> omega
    _ = _ := by cases p; exact full_tiling F; exact upper_tiling F

noncomputable def windowSum (s : ℂ) (κ : ℝ) (L : ℕ) : ℂ :=
  ∑ n ∈ Ico L 1000000, cellMean n*sampleWeight s κ n (cellRight n)

noncomputable def rowWindow (s : ℂ) (κ : ℝ) (k : ℕ) : ℂ :=
  windowWeight s κ ((binRow k).right/1000000) *
      ∑ n ∈ Ico (binRow k).left (binRow k).right, cellMean n*
       binCubic (s+1) ((((binRow k).right-n:ℕ):ℂ)/((binRow k).right:ℂ))

theorem windowSum_rows (s : ℂ) (κ : ℝ) (p : Bool) :
    windowSum s κ (if p then 500000 else 366026) =
    ∑ k ∈ range (if p then 245 else 311), rowWindow s κ k := by
  unfold windowSum; rw [←tiling_Ico _ p]
  apply sum_congr rfl; intro k hk
  have hK := mem_range.mp hk
  have hk' : k < 311 := by cases p <;> simp_all <;> omega
  unfold rowWindow; rw [mul_sum]; apply sum_congr rfl; intro n hn
  rw [cellRight_row k n hk' hn]; unfold sampleWeight; ring

end A079411
end

-- BinAgreementCore
section
section
namespace OMA.A079411.CenterCert
open FiniteMoment OMA.A079411.Compact

def pCached (base fw0 fw1 fw2 : ℕ) (n : ℕ) : ℕ :=
  let k := n/1024
  field (if k=base then fw0 else if k=base+1 then fw1 else fw2) (n%1024)

def pairTail (f : ℕ → ℕ) (r : ℕ) : ℕ → ℕ → ℕ → Totals → Totals
  | 0, _, _, t => t
  | k+1,n,v,t =>
    let w := f (n+2)
    let t1 := t.addRow (v+(w-1)) (2*n+1) (r-n)
    let t2 := t1.addRow ((w-1)+w) (2*(n+1)+1) (r-(n+1))
    pairTail f r k (n+2) w t2

def pairCheck (k : ℕ) : Bool :=
  let row := binRow k
  let l := row.left
  let r := row.right
  let b := l/1024
  let f := pCached b (fword b) (fword (b+1)) (fword (b+2))
  decide (pairTail f r ((r-l)/2) l (f l) Totals.zero = row.totals)

def pairBatch (k : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => pairCheck (k+n) && pairBatch k n

end OMA.A079411.CenterCert
end

section
namespace OMA.A079411.CenterCert
open FiniteMoment OMA.A079411.Compact

theorem plain_step (f : ℕ → ℕ) (l r i : ℕ) :
    (cells f l r (i+1)).1 = (cells f l r i).1.addRow
      (f (l+i) + f (l+i+1)) (2*(l+i)+1) (r-(l+i)) := by
  simp only [cells,cells_last]

private theorem tail_pairs {f g : ℕ → ℕ} (l r total : ℕ)
    (hread : ∀ j ≤ total, g (l+2*j) = f (l+2*j))
    (hpair : ∀ j < total, f (l+2*j+1) = f (l+2*j+2)-1) (len k : ℕ) (hk : k+len ≤ total) :
    pairTail g r len (l+2*k) (f (l+2*k)) (cells f l r (2*k)).1 =
    (cells f l r (2*(k+len))).1 := by
  induction len generalizing k with
  | zero => simp [pairTail]
  | succ len ih =>
    have hA : l+2*k+2=l+2*(k+1) := by omega
    have hB : 2*(k+1)=2*k+1+1 := by omega
    have he : g (l+2*k+2)=f (l+2*k+2) := by rw [hA,hread _ (by omega)]
    have ho := hpair k (by omega)
    have hf := ih (k+1) (by omega)
    rw [hB,plain_step,plain_step] at hf
    simp only [show l+(2*k+1)=l+2*k+1 by omega,show l+2*k+1+1=l+2*k+2 by omega,ho] at hf
    rw [pairTail,he]
    simpa only [show l+(2*k+1+1)=l+2*k+2 by omega,show k+1+len=k+(len+1) by omega] using hf

private theorem cached_eq {l r n : ℕ} (hl : l ≤ n) (hr : n ≤ r) (hs : r-l ≤ 2048) :
    pCached (l/1024) (fword (l/1024)) (fword (l/1024+1)) (fword (l/1024+2)) n = fval n := by
  change field _ _ = field (fword (n/1024)) _
  split_ifs with h h'
  · rw [h]
  · rw [h']
  · have hz : n/1024=l/1024+2 := by omega
    rw [hz]

private theorem true_pair (n : ℕ) (h : 2 ≤ n) (he : n%2=0) :
    _root_.A079411.f (n+1) = _root_.A079411.f (n+2)-1 := by
  rw [_root_.A079411.recurrence (n+1) (by omega),_root_.A079411.recurrence (n+2) (by omega),
    show (n+2+1)/2=(n+1+1)/2 by omega]
  have h1 := _root_.A079411.f_le ((n+1+1)/2)
  have h2 := _root_.A079411.f_le (_root_.A079411.f ((n+1+1)/2))
  omega

theorem pairCheck_sound (k : ℕ) (hk : k < 311) (h : pairCheck k = true) :
    (cells fval (binRow k).left (binRow k).right ((binRow k).right-(binRow k).left)).1 = (binRow k).totals := by
  have hb := bin_shape k hk
  let l := (binRow k).left
  let r := (binRow k).right
  let t := (r-l)/2
  have even' : ∀ j : Fin 311, (binRow j.val).left%2=0 ∧ (binRow j.val).right%2=0 := by decide +kernel
  obtain ⟨hl2,hr2⟩ := even' ⟨k,hk⟩
  change l%2=0 at hl2
  change r%2=0 at hr2
  have hl : 366026 ≤ l := hb.1
  have hlr : l < r := hb.2.1
  have hr : r ≤ 1000000 := hb.2.2.1
  have hw : r-l ≤ 2048 := hb.2.2.2.1
  have ht : 2*t = r-l := by dsimp [t];omega
  let g := pCached (l/1024) (fword (l/1024)) (fword (l/1024+1)) (fword (l/1024+2))
  have hread (j : ℕ) (hj : j ≤ t) : g (l+2*j) = fval (l+2*j) := cached_eq (by omega) (by omega) hw
  have hf := fval_agrees _root_.A079411.f_zero _root_.A079411.f_one _root_.A079411.f_le _root_.A079411.recurrence
  have hpair (j : ℕ) (hj : j < t) : fval (l+2*j+1)=fval (l+2*j+2)-1 := by
    rw [hf _ (by omega),hf _ (by omega)]
    exact true_pair _ (by omega) (by omega)
  have hc := tail_pairs l r t hread hpair t 0 (by omega)
  simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,cells,ht] at hc
  have hg : g l = fval l := by simpa using hread 0 (Nat.zero_le _)
  change decide (pairTail g r t l (g l) Totals.zero = (binRow k).totals) = true at h
  exact hc.symm.trans (hg ▸ of_decide_eq_true h)

end OMA.A079411.CenterCert
end

section
namespace OMA.A079411.ByteMoments
open FiniteMoment OMA.A079411.Compact CenterCert

structure Four where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  deriving DecidableEq

def byteTable : ℕ := 0x1188036c00cc004009680214008c00310cbf0285009b0033049f012d005b00240eee02da00a8003506ce0182006800260a2501f3007700280205009b003700191043031700b30037082301bf007300280b7a02300082002a035a00d80042001b0da90285008f002c0589012d004f001d08e0019e005e001f00c00046001e00101100034000bc003908e001e8007c002a0c370259008b002c04170101004b001d0e6602ae0098002e064601560058001f099d01c700670021017d006f002700120fbb02eb00a30030079b0193006300210af202040072002302d200ac003200140d210259007f002505010101003f001608580172004e00180038001a000e0009115b035900c3003b093b02010083002c0c9202720092002e0472011a0052001f0ec102c7009f003006a1016f005f002109f801e0006e002301d80088002e00141016030400aa003207f601ac006a00230b4d021d00790025032d00c5003900160d7c027200860027055c011a0046001808b3018b0055001a009300330015000b10d3032d00b3003408b301d5007300250c0a02460082002703ea00ee004200180e39029b008f002906190143004f001a097001b4005e001c0150005c001e000d0f8e02d8009a002b076e0180005a001c0ac501f10069001e02a500990029000f0cf402460076002004d400ee00360011082b015f00450013000b000700050004117e036600c8003d095e020e0088002e0cb5027f0097003004950127005700210ee402d400a4003206c4017c006400230a1b01ed0073002501fb0095003300161039031100af0034081901b9006f00250b70022a007e0027035000d2003e00180d9f027f008b0029057f0127004b001a08d60198005a001c00b60040001a000d10f6033a00b8003608d601e2007800270c2d025300870029040d00fb0047001a0e5c02a80094002b063c01500054001c099301c10063001e017300690023000f0fb102e5009f002d0791018d005f001e0ae801fe006e002002c800a6002e00110d170253007b002204f700fb003b0013084e016c004a0015002e0014000a00061151035300bf0038093101fb007f00290c88026c008e002b04680114004e001c0eb702c1009b002d06970169005b001e09ee01da006a002001ce0082002a0011100c02fe00a6002f07ec01a6006600200b43021700750022032300bf003500130d72026c00820024055201140042001508a90185005100170089002d0011000810c9032700af003108a901cf006f00220c000240007e002403e000e8003e00150e2f0295008b0026060f013d004b0017096601ae005a001901460056001a000a0f8402d2009600280764017a005600190abb01eb0065001b029b00930025000c0cea02400072001d04ca00e80032000e082101590041001000010001000100011187036b00cb003f09670213008b00300cbe0284009a0032049e012c005a00230eed02d900a7003406cd0181006700250a2401f2007600270204009a003600181042031600b20036082201be007200270b79022f00810029035900d70041001a0da80284008e002b0588012c004e001c08df019d005d001e00bf0045001d000f10ff033f00bb003808df01e7007b00290c360258008a002b04160100004a001c0e6502ad0097002d064501550057001e099c01c600660020017c006e002600110fba02ea00a2002f079a0192006200200af102030071002202d100ab003100130d200258007e002405000100003e001508570171004d001700370019000d0008115a035800c2003a093a02000082002b0c9102710091002d047101190051001e0ec002c6009e002f06a0016e005e002009f701df006d002201d70087002d00131015030300a9003107f501ab006900220b4c021c00780024032c00c4003800150d7b027100850026055b01190045001708b2018a00540019009200320014000a10d2032c00b2003308b201d4007200240c0902450081002603e900ed004100170e38029a008e002806180142004e0019096f01b3005d001b014f005b001d000c0f8d02d70099002a076d017f0059001b0ac401f00068001d02a400980028000e0cf302450075001f04d300ed00350010082a015e00440012000a000600040003117d036500c7003c095d020d0087002d0cb4027e0096002f04940126005600200ee302d300a3003106c3017b006300220a1a01ec0072002401fa0094003200151038031000ae0033081801b8006e00240b6f0229007d0026034f00d1003d00170d9e027e008a0028057e0126004a001908d501970059001b00b5003f0019000c10f5033900b7003508d501e1007700260c2c025200860028040c00fa004600190e5b02a70093002a063b014f0053001b099201c00062001d017200680022000e0fb002e4009e002c0790018c005e001d0ae701fd006d001f02c700a5002d00100d160252007a002104f600fa003a0012084d016b00490014002d0013000900051150035200be0037093001fa007e00280c87026b008d002a04670113004d001b0eb602c0009a002c06960168005a001d09ed01d90069001f01cd008100290010100b02fd00a5002e07eb01a50065001f0b42021600740021032200be003400120d71026b00810023055101130041001408a80184005000160088002c0010000710c8032600ae003008a801ce006e00210bff023f007d002303df00e7003d00140e2e0294008a0025060e013c004a0016096501ad0059001801450055001900090f8302d10095002707630179005500180aba01ea0064001a029a00920024000b0ce9023f0071001c04c900e70031000d082001580040000f0000000000000000

def unpack (z : ℕ) : Four := ⟨z%65536,(z >>> 16)%65536,(z >>> 32)%65536,z >>> 48⟩

def readByte (mask : ℕ) := unpack ((byteTable >>> (64*mask))%18446744073709551616)

def localSpec (m : ℕ) : Four :=
  let v := fun i => Stream.rank i m + Stream.rank (i+1) m
  ⟨1*v 0+1*v 1+1*v 2+1*v 3+1*v 4+1*v 5+1*v 6+1*v 7,8*v 0+7*v 1+6*v 2+5*v 3+4*v 4+3*v 5+2*v 6+1*v 7,64*v 0+49*v 1+36*v 2+25*v 3+16*v 4+9*v 5+4*v 6+1*v 7,512*v 0+343*v 1+216*v 2+125*v 3+64*v 4+27*v 5+8*v 6+1*v 7⟩

set_option maxRecDepth 10000 in
private theorem checkedTable : ∀ m : Fin 256, readByte m.val = localSpec m.val := by decide +kernel

def shift (z : Four) (w : ℕ) : Four := ⟨z.c0,z.c1+w*z.c0,z.c2+w*(2*z.c1+w*z.c0),
  z.c3+w*(3*z.c2+w*(3*z.c1+w*z.c0))⟩

def addBlock (t : Totals) (v n w m : ℕ) : Totals :=
  let q := readByte m
  let a := shift (⟨q.c0+16*v,q.c1+72*v,q.c2+408*v,q.c3+2592*v⟩) w
  let b := shift (⟨16*n+64,72*n+204,408*n+876,2592*n+4488⟩) w
  ⟨t.f0+a.c0,t.f1+a.c1,t.f2+a.c2,t.f3+a.c3,t.n0+b.c0,t.n1+b.c1,t.n2+b.c2,t.n3+b.c3⟩

def plainBlock (t : Totals) (v n w m : ℕ) : Totals :=
  let t := t.addRow ((v+Stream.rank 0 m)+(v+Stream.rank 1 m)) (2*(n+0)+1) (w+8)
  let t := t.addRow ((v+Stream.rank 1 m)+(v+Stream.rank 2 m)) (2*(n+1)+1) (w+7)
  let t := t.addRow ((v+Stream.rank 2 m)+(v+Stream.rank 3 m)) (2*(n+2)+1) (w+6)
  let t := t.addRow ((v+Stream.rank 3 m)+(v+Stream.rank 4 m)) (2*(n+3)+1) (w+5)
  let t := t.addRow ((v+Stream.rank 4 m)+(v+Stream.rank 5 m)) (2*(n+4)+1) (w+4)
  let t := t.addRow ((v+Stream.rank 5 m)+(v+Stream.rank 6 m)) (2*(n+5)+1) (w+3)
  let t := t.addRow ((v+Stream.rank 6 m)+(v+Stream.rank 7 m)) (2*(n+6)+1) (w+2)
  let t := t.addRow ((v+Stream.rank 7 m)+(v+Stream.rank 8 m)) (2*(n+7)+1) (w+1)
  t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_correct (t : Totals) (v n w m : ℕ) (hm : m<256) :
    addBlock t v n w m = plainBlock t v n w m := by
  have h := checkedTable ⟨m,hm⟩
  change readByte m = localSpec m at h
  simp only [addBlock,h,localSpec,shift,plainBlock,Totals.addRow]
  congr 1 <;> ring

end OMA.A079411.ByteMoments
end

section
namespace OMA.A079411.ByteMoments
open FiniteMoment OMA.A079411.Compact CenterCert

def byteCount (x : ℕ) : ℕ :=
  let pop := fun a : ℕ => (0x4332322132212110 >>> (4*(a &&& 15))) &&& 15
  pop x + pop (x >>> 4)

def getMask (base b0 b1 b2 n : ℕ) : ℕ :=
  let block := n/1024
  let diffs := if block = base then b0 else if block = base+1 then b1 else b2
  (diffs >>> (n%1024))%256

def byteLoop (get : ℕ → ℕ) (r : ℕ) : ℕ → ℕ → ℕ → Totals → Totals
  | 0, _, _, t => t
  | len+1, n, v, t =>
    let m := get n
    byteLoop get r len (n+8) (v+byteCount m) (addBlock t v n (r-(n+8)) m)

def byteCheck (k : ℕ) : Bool :=
  let row := binRow k
  let l := row.left
  let r := row.right
  let b := l/1024
  let get := getMask b (Stream.diffWord (fword b)) (Stream.diffWord (fword (b+1)))
    (Stream.diffWord (fword (b+2)))
  decide (byteLoop get r ((r-l)/8) l (fval l) Totals.zero = row.totals)

def byteBatch (k : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => byteCheck (k+n) && byteBatch k n

end OMA.A079411.ByteMoments
end

section
namespace OMA.A079411.ByteMoments
open OMA.A079411.Compact CenterCert FiniteMoment

theorem eight_steps (f : ℕ → ℕ) (l r p n w v m : ℕ) (hn : n=l+p) (hr : r=n+8+w)
    (hv : ∀ i ≤ 8, f (n+i)=v+Stream.rank i m) :
    (cells f l r (p+8)).1 = plainBlock (cells f l r p).1 v n w m := by
  have step (i : ℕ) (hi : i < 8) : (cells f l r (p+(i+1))).1 =
      (cells f l r (p+i)).1.addRow ((v+Stream.rank i m)+(v+Stream.rank (i+1) m))
        (2*(n+i)+1) (w+(8-i)) := by
    rw [show p+(i+1)=p+i+1 by omega,plain_step,show l+(p+i)=n+i by omega,
      show n+i+1=n+(i+1) by omega,hv i (by omega),hv (i+1) (by omega),
      show r-(n+i)=w+(8-i) by omega]
  rw [step 7 (by decide),step 6 (by decide),step 5 (by decide),step 4 (by decide),
    step 3 (by decide),step 2 (by decide),step 1 (by decide),step 0 (by decide)]
  rfl

private theorem pop_byte : ∀ i : Fin 256, byteCount i.val = Stream.rank 8 i.val := by decide +kernel

theorem byteLoop_correct {f get : ℕ → ℕ} (l r total : ℕ) (hr : l+8*total ≤ r)
    (correct : ∀ j < total, let n := l+8*j
      get n < 256 ∧ ∀ i ≤ 8, f (n+i) = f n + Stream.rank i (get n))
    (len k : ℕ) (hk : k+len ≤ total) :
    byteLoop get r len (l+8*k) (f (l+8*k)) (cells f l r (8*k)).1 =
      (cells f l r (8*(k+len))).1 := by
  induction len generalizing k with
  | zero => simp [byteLoop]
  | succ len ih =>
    let n := l+8*k
    have ht : k < total := by omega
    obtain ⟨hgm,hf⟩ := correct k ht
    have hc := eight_steps f l r (8*k) n (r-(n+8)) (f n) (get n) rfl (by dsimp [n];omega) hf
    have h8 := hf 8 (by decide)
    have hp := pop_byte ⟨get n,hgm⟩
    change byteCount (get n) = Stream.rank 8 (get n) at hp
    have htail := ih (k+1) (by omega)
    rw [show l+8*(k+1) = n+8 by dsimp [n];omega,show 8*(k+1)=8*k+8 by omega,hc,←block_correct _ _ _ _ _ hgm] at htail
    rw [byteLoop]
    change byteLoop get r len (n+8) (f n+byteCount (get n))
      (addBlock _ (f n) n (r-(n+8)) (get n)) = _
    rw [hp,←h8]
    simpa only [show k+1+len=k+(len+1) by omega] using htail

private theorem rank_mod_byte (i x : ℕ) (hi : i ≤ 8) :
    Stream.rank i (x%256) = Stream.rank i x := by
  interval_cases i <;> simp [Stream.rank,Nat.div_div_eq_div_mul] <;> omega

def WordMatch : Prop := ∀ k i, k < 976 → i ≤ 1024 →
  fval (1024*k+i) = fval (1024*k) + Stream.rank i (Stream.diffWord (fword k))

private theorem getMask_correct {l r n : ℕ} (hl : l ≤ n) (hr : n ≤ r) (hsize : r-l ≤ 2048) :
    getMask (l/1024) (Stream.diffWord (fword (l/1024))) (Stream.diffWord (fword (l/1024+1)))
      (Stream.diffWord (fword (l/1024+2))) n = (Stream.diffWord (fword (n/1024)) >>> (n%1024))%256 := by
  unfold getMask
  by_cases h : n/1024=l/1024
  · simp [h]
  · by_cases h' : n/1024=l/1024+1
    · simp [h']
    · have e : n/1024=l/1024+2 := by omega
      simp [e]

private theorem byte_structure :
    ∀ j : Fin 311, 1 ≤ j.val → j.val < 310 →
    (binRow j.val).left%8=0 ∧ (binRow j.val).right%8=0 ∧ (binRow j.val).right<999424 := by
  decide +kernel

theorem byteCheck_sound (word : WordMatch) (k : ℕ) (h1 : 1 ≤ k) (h310 : k < 310) (h : byteCheck k=true) :
    (cells fval (binRow k).left (binRow k).right ((binRow k).right-(binRow k).left)).1 = (binRow k).totals := by
  let l := (binRow k).left
  let r := (binRow k).right
  let K := l/1024
  let get := getMask K (Stream.diffWord (fword K)) (Stream.diffWord (fword (K+1))) (Stream.diffWord (fword (K+2)))
  obtain ⟨hlo,hro,h999⟩ := byte_structure ⟨k,by omega⟩ h1 h310
  change l%8=0 at hlo
  change r%8=0 at hro
  change r<999424 at h999
  have hbin := bin_shape k (by omega)
  have hl : l ≤ r := hbin.2.1.le
  have hw : r-l ≤ 2048 := hbin.2.2.2.1
  let total := (r-l)/8
  have length : 8*total=r-l := by dsimp [total];omega
  have hget (j : ℕ) (hj : j<total) : let n := l+8*j
      get n < 256 ∧ ∀ i ≤ 8, fval (n+i)=fval n + Stream.rank i (get n) := by
    dsimp only
    let n := l+8*j
    have hn : get n=(Stream.diffWord (fword (n/1024)) >>> (n%1024))%256 :=
      getMask_correct (by dsimp [n];omega) (by dsimp [n];omega) hw
    change get n < _ ∧ _
    rw [hn]
    refine ⟨Nat.mod_lt _ (by decide),?_⟩
    intro i hi
    have bk : n/1024<976 := by dsimp [n];omega
    have hi0 : n%8=0 := by dsimp [n];omega
    have small : n%1024+i≤1024 := by omega
    have atn := word (n/1024) (n%1024) bk (by omega)
    have atj := word (n/1024) (n%1024+i) bk small
    rw [show 1024*(n/1024)+(n%1024)=n by omega] at atn
    rw [show 1024*(n/1024)+(n%1024+i)=n+i by omega,Stream.rank_add] at atj
    rw [rank_mod_byte _ _ hi,Nat.shiftRight_eq_div_pow]
    change fval (n+i)=fval n + _
    rw [atj,atn]
    omega
  have hc := byteLoop_correct l r total (by omega) hget total 0 (by omega)
  simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,cells,length] at hc
  change decide (byteLoop get r total l (fval l) Totals.zero = (binRow k).totals) = true at h
  exact hc.symm.trans (of_decide_eq_true h)

end OMA.A079411.ByteMoments
end

section
namespace OMA.A079411.CenterCert
open FiniteMoment OMA.A079411.Compact OMA.A079411.ByteMoments

def rowCheck (k : ℕ) : Bool :=
  let r := binRow k
  decide ((cells fval r.left r.right (r.right-r.left)).1 = r.totals)

private def optRow (k : ℕ) : Bool :=
  if k < 311 then
    if 1 ≤ k ∧ k < 310 then byteCheck k else pairCheck k
  else rowCheck k

set_option maxRecDepth 20000 in
private theorem optRow_sound (word : WordMatch) {k : ℕ} (h : optRow k = true) : rowCheck k = true := by
  unfold optRow at h
  split_ifs at h with hl hmid
  · unfold rowCheck
    apply decide_eq_true
    exact byteCheck_sound word k hmid.1 hmid.2 h
  · unfold rowCheck
    apply decide_eq_true
    exact pairCheck_sound k hl h
  · exact h

def rowBatch (k : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => optRow (k+n) && rowBatch k n

theorem rowBatch_spec_of_word (word : WordMatch) {k n i : ℕ} (h : rowBatch k n = true)
    (h1 : k ≤ i) (h2 : i < k+n) : rowCheck i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : i = k+n
    · exact eq ▸ optRow_sound word ha
    · exact ih hb (by omega)

end OMA.A079411.CenterCert
end

section
namespace OMA.A079411.CenterCert
open ByteMoments

theorem rowBatch_spec {k n i : ℕ} (h : rowBatch k n = true) (h1 : k ≤ i) (h2 : i < k+n) :
    rowCheck i = true := by
  apply rowBatch_spec_of_word _ h h1 h2
  intro w j hw hj
  exact Stream.certifiedWord w j (by omega) hj (Or.inl hw)

end OMA.A079411.CenterCert
end
end

-- BinAgreement0
section
namespace OMA.A079411.CenterCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup0 : rowBatch 0 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup8 : rowBatch 8 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup16 : rowBatch 16 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup24 : rowBatch 24 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup32 : rowBatch 32 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup40 : rowBatch 40 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup48 : rowBatch 48 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup56 : rowBatch 56 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup64 : rowBatch 64 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup72 : rowBatch 72 8 = true := by decide +kernel
end OMA.A079411.CenterCert
end

-- BinAgreement1
section
namespace OMA.A079411.CenterCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup80 : rowBatch 80 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup88 : rowBatch 88 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup96 : rowBatch 96 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup104 : rowBatch 104 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup112 : rowBatch 112 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup120 : rowBatch 120 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup128 : rowBatch 128 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup136 : rowBatch 136 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup144 : rowBatch 144 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup152 : rowBatch 152 8 = true := by decide +kernel
end OMA.A079411.CenterCert
end

-- BinAgreement2
section
namespace OMA.A079411.CenterCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup160 : rowBatch 160 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup168 : rowBatch 168 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup176 : rowBatch 176 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup184 : rowBatch 184 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup192 : rowBatch 192 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup200 : rowBatch 200 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup208 : rowBatch 208 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup216 : rowBatch 216 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup224 : rowBatch 224 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup232 : rowBatch 232 8 = true := by decide +kernel
end OMA.A079411.CenterCert
end

-- BinAgreement3
section
namespace OMA.A079411.CenterCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup240 : rowBatch 240 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup248 : rowBatch 248 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup256 : rowBatch 256 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup264 : rowBatch 264 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup272 : rowBatch 272 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup280 : rowBatch 280 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup288 : rowBatch 288 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup296 : rowBatch 296 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowGroup304 : rowBatch 304 7 = true := by decide +kernel
end OMA.A079411.CenterCert
end

-- BinAgreement
section
namespace OMA.A079411.CenterCert
open FiniteMoment Compact
theorem bin_agrees (k : ℕ) (hk : k < 311) (j : Fin 4) :
    bin fval (binRow k).left (binRow k).right j = (binRow k).totals.atIndex j := by
  have h : rowCheck k = true := by
    by_cases h0 : k < 8
    · exact rowBatch_spec rowGroup0 (by omega) (by omega)
    by_cases h8 : k < 16
    · exact rowBatch_spec rowGroup8 (by omega) (by omega)
    by_cases h16 : k < 24
    · exact rowBatch_spec rowGroup16 (by omega) (by omega)
    by_cases h24 : k < 32
    · exact rowBatch_spec rowGroup24 (by omega) (by omega)
    by_cases h32 : k < 40
    · exact rowBatch_spec rowGroup32 (by omega) (by omega)
    by_cases h40 : k < 48
    · exact rowBatch_spec rowGroup40 (by omega) (by omega)
    by_cases h48 : k < 56
    · exact rowBatch_spec rowGroup48 (by omega) (by omega)
    by_cases h56 : k < 64
    · exact rowBatch_spec rowGroup56 (by omega) (by omega)
    by_cases h64 : k < 72
    · exact rowBatch_spec rowGroup64 (by omega) (by omega)
    by_cases h72 : k < 80
    · exact rowBatch_spec rowGroup72 (by omega) (by omega)
    by_cases h80 : k < 88
    · exact rowBatch_spec rowGroup80 (by omega) (by omega)
    by_cases h88 : k < 96
    · exact rowBatch_spec rowGroup88 (by omega) (by omega)
    by_cases h96 : k < 104
    · exact rowBatch_spec rowGroup96 (by omega) (by omega)
    by_cases h104 : k < 112
    · exact rowBatch_spec rowGroup104 (by omega) (by omega)
    by_cases h112 : k < 120
    · exact rowBatch_spec rowGroup112 (by omega) (by omega)
    by_cases h120 : k < 128
    · exact rowBatch_spec rowGroup120 (by omega) (by omega)
    by_cases h128 : k < 136
    · exact rowBatch_spec rowGroup128 (by omega) (by omega)
    by_cases h136 : k < 144
    · exact rowBatch_spec rowGroup136 (by omega) (by omega)
    by_cases h144 : k < 152
    · exact rowBatch_spec rowGroup144 (by omega) (by omega)
    by_cases h152 : k < 160
    · exact rowBatch_spec rowGroup152 (by omega) (by omega)
    by_cases h160 : k < 168
    · exact rowBatch_spec rowGroup160 (by omega) (by omega)
    by_cases h168 : k < 176
    · exact rowBatch_spec rowGroup168 (by omega) (by omega)
    by_cases h176 : k < 184
    · exact rowBatch_spec rowGroup176 (by omega) (by omega)
    by_cases h184 : k < 192
    · exact rowBatch_spec rowGroup184 (by omega) (by omega)
    by_cases h192 : k < 200
    · exact rowBatch_spec rowGroup192 (by omega) (by omega)
    by_cases h200 : k < 208
    · exact rowBatch_spec rowGroup200 (by omega) (by omega)
    by_cases h208 : k < 216
    · exact rowBatch_spec rowGroup208 (by omega) (by omega)
    by_cases h216 : k < 224
    · exact rowBatch_spec rowGroup216 (by omega) (by omega)
    by_cases h224 : k < 232
    · exact rowBatch_spec rowGroup224 (by omega) (by omega)
    by_cases h232 : k < 240
    · exact rowBatch_spec rowGroup232 (by omega) (by omega)
    by_cases h240 : k < 248
    · exact rowBatch_spec rowGroup240 (by omega) (by omega)
    by_cases h248 : k < 256
    · exact rowBatch_spec rowGroup248 (by omega) (by omega)
    by_cases h256 : k < 264
    · exact rowBatch_spec rowGroup256 (by omega) (by omega)
    by_cases h264 : k < 272
    · exact rowBatch_spec rowGroup264 (by omega) (by omega)
    by_cases h272 : k < 280
    · exact rowBatch_spec rowGroup272 (by omega) (by omega)
    by_cases h280 : k < 288
    · exact rowBatch_spec rowGroup280 (by omega) (by omega)
    by_cases h288 : k < 296
    · exact rowBatch_spec rowGroup288 (by omega) (by omega)
    by_cases h296 : k < 304
    · exact rowBatch_spec rowGroup296 (by omega) (by omega)
    exact rowBatch_spec rowGroup304 (by omega) (by omega)
  unfold rowCheck at h
  exact congrArg (fun t : Totals => t.atIndex j) (of_decide_eq_true h)
end OMA.A079411.CenterCert
end

-- ActualFiniteSignal
section
namespace OMA.A079411.CenterCert

open _root_.A079411

noncomputable def actualCubicBlock (s : ℂ) (left B : ℕ) : ℂ :=
  cubicWindowCoef s left B * ∑ n ∈ Finset.Ico left B,
    (((err n+err (n+1):ℝ):ℂ)/(2*1000000)) *
      binCubic (s+1) (((B-n:ℕ):ℂ)/(B:ℂ))

theorem realBlock_actual (i : Fin 3) (k : ℕ) (hk : k<311) :
    realBlock i (binRow k).left (binRow k).right (binRow k).totals.atIndex =
    actualCubicBlock (compactCenter i) (binRow k).left (binRow k).right := by
  have hb := bin_shape k hk
  let b := binRow k
  have hm : b.totals.atIndex = FiniteMoment.bin Compact.fval b.left b.right :=
    funext (fun j => (bin_agrees k hk j).symm)
  have hf := Compact.fval_agrees f_zero f_one f_le recurrence
  change realBlock i b.left b.right b.totals.atIndex = actualCubicBlock _ b.left b.right
  rw [hm,realBlock_cells _ _ _ _ hb.2.1.le (by change 0 < (binRow k).right;omega)]
  unfold actualCubicBlock
  apply congrArg (fun z : ℂ => cubicWindowCoef (compactCenter i) b.left b.right * z)
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n < (binRow k).right := (Finset.mem_Ico.mp hn).2
  rw [hf n (by omega), hf (n+1) (by omega)]
  change _ = (((err n+err (n+1):ℝ):ℂ)/(2*1000000)) * _
  simp only [err,show alpha=_root_.A079411.alpha from rfl]
  push_cast;ring

theorem actual_signal_lower :
    99995/100000 ≤ (∑ i : Fin 3, _root_.A079411.KernelNodes.cfun i *
      ∑ k ∈ Finset.range 311, actualCubicBlock (compactCenter i) (binRow k).left (binRow k).right).re := by
  have he (i : Fin 3) : (∑ k ∈ Finset.range 311, realBlock i (binRow k).left (binRow k).right (binRow k).totals.atIndex)
      = (∑ k ∈ Finset.range 311, actualCubicBlock (compactCenter i) (binRow k).left (binRow k).right) :=
    Finset.sum_congr rfl (fun k hk => realBlock_actual i k (Finset.mem_range.mp hk))
  simpa only [he] using signal_lower_complex

end OMA.A079411.CenterCert
end

-- WindowScale
section
open MeasureTheory Set
namespace A079411

private theorem scaled_piece (s : ℂ) (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) :
    (horizon:ℂ)^s * (k:ℂ)^s * (∫ x in k*horizon..horizon, signal x*(x:ℂ)^(-s-1)) =
      ∫ x in k..1, (interpolate err (1000000*x):ℂ)*windowWeight s k x := by
  let F := fun x : ℝ => signal x*(x:ℂ)^(-s-1)
  have hN : 0 < horizon := by norm_num [horizon]
  have hNc : (horizon:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hp : (horizon:ℂ)^s*(horizon:ℂ)*(horizon:ℂ)^(-s-1) = 1 := by
    calc
      _ = (horizon:ℂ)^(s+1) * (horizon:ℂ)^(-s-1) := by rw [Complex.cpow_add _ _ hNc,Complex.cpow_one]
      _ = (horizon:ℂ)^((s+1)+(-s-1)) := (Complex.cpow_add _ _ hNc).symm
      _ = 1 := by rw [show s+1+(-s-1)=0 by ring, Complex.cpow_zero]
  have sc := intervalIntegral.smul_integral_comp_mul_left (a := k) (b := (1:ℝ)) F horizon
  rw [mul_one,mul_comm horizon k,Complex.real_smul] at sc
  change (horizon:ℂ)^s * (k:ℂ)^s * (∫ x in k*horizon..horizon, F x) = _
  rw [←sc, ←mul_assoc, ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' := hk.trans_le ((uIcc_of_le hk1 ▸ hx).1)
  dsimp only
  rw [windowWeight_eq s hk hx']
  dsimp only [F,signal]
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hN.le hx'.le]
  change _ = (interpolate err (horizon*x):ℂ)*_
  linear_combination ((interpolate err (horizon*x):ℂ)*(k:ℂ)^s*(x:ℂ)^(-s-1))*hp

theorem normalizedWindow_scaled (s : ℂ) :
    normalizedWindow s = (alpha:ℂ) * (∫ x in (1/2:ℝ)..1, (interpolate err (1000000*x):ℂ)*windowWeight s (1/2) x)
    + (∫ x in (alpha/2)..1, (interpolate err (1000000*x):ℂ)*windowWeight s (alpha/2) x) := by
  have hb := alpha_scalar_bounds
  rw [normalizedWindow, window, mul_add, ←scaled_piece s (1/2) (by norm_num) (by norm_num),
    ←scaled_piece s (alpha/2) (by linarith [hb.1]) (by linarith [hb.2])]
  ring

end A079411
end

-- WindowBins
section
open Finset
namespace A079411
open OMA.A079411.CenterCert

private theorem true_row (s : ℂ) (k : ℕ) (hk : k<311) :
    actualCubicBlock s (binRow k).left (binRow k).right =
     (if k<245 then (alpha:ℂ)*rowWindow s (1/2) k else 0) + rowWindow s (alpha/2) k := by
  let r := binRow k
  have split := (bin_shape k hk).2.2.2.2.1
  unfold actualCubicBlock cubicWindowCoef rowWindow
  have hc (n : ℕ) : (((err n+err (n+1):ℝ):ℂ)/(2*1000000))=cellMean n := by
    simp [cellMean]
  simp_rw [hc]
  rw [show OMA.A079411.CenterCert.alpha=alpha from rfl]
  by_cases h : k < 245
  · simp only [if_pos (split.mpr h),if_pos h]; ring
  · simp only [if_neg (fun h' => h (split.mp h')),if_neg h,zero_add]

private theorem sum_first (a b : ℕ) (h : a ≤ b) (f : ℕ → ℂ) :
    (∑ k ∈ range b, if k<a then f k else 0) = ∑ k ∈ range a, f k := by
  have hs : (range b).filter (fun n => n<a) = range a := by ext n; simp; omega
  rw [←sum_filter,hs]

theorem bins_decompose (i : Fin 3) :
    ∑ k ∈ range 311, realBlock i (binRow k).left (binRow k).right (binRow k).totals.atIndex =
      (alpha:ℂ)*windowSum (compactCenter i) (1/2) 500000 + windowSum (compactCenter i) (alpha/2) 366026 := by
  let s := compactCenter i
  have row (k : ℕ) (hk : k∈range 311) := (realBlock_actual i k (mem_range.mp hk)).trans
    (true_row s k (mem_range.mp hk))
  rw [sum_congr rfl row,sum_add_distrib]
  have ha := windowSum_rows s (1/2) true
  have hb := windowSum_rows s (alpha/2) false
  simp only [if_true, Bool.false_eq_true,if_false] at ha hb
  change _ = (alpha:ℂ)*windowSum s (1/2) 500000+windowSum s (alpha/2) 366026
  rw [ha,hb,mul_sum]
  exact congrArg (fun z => z+ _) (sum_first 245 311 (by decide) _)

private theorem true_size (i : Fin 3) (s : ℂ) (near : ‖s-compactCenter i‖ ≤ 1/100000) :
    0 ≤ s.re ∧ ‖s+1‖ ≤ 61 := by
  have re := Complex.abs_re_le_norm (s-compactCenter i)
  rw [Complex.sub_re] at re
  have bh := center_re_bound i
  have cc : ‖compactCenter i+1‖ ≤ 609/10 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have u : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases u with rfl|rfl|rfl <;> norm_num [OMA.A079411.center]
  have tri := norm_add_le (s-compactCenter i) (compactCenter i+1)
  rw [show s-compactCenter i+(compactCenter i+1)=s+1 by ring] at tri
  constructor <;> linarith [abs_le.mp (re.trans near)]

theorem aggregate_approx (base : originBase) (i : Fin 3) (s : ℂ)
    (near : ‖s-compactCenter i‖ ≤ 1/100000) :
    ‖((alpha:ℂ)*(∫ x in (1/2:ℝ)..1, (interpolate err (1000000*x):ℂ)*windowWeight s (1/2) x) +
       ∫ x in (alpha/2)..1, (interpolate err (1000000*x):ℂ)*windowWeight s (alpha/2) x) -
       ∑ k ∈ Finset.range 311, realBlock i (binRow k).left (binRow k).right (binRow k).totals.atIndex‖ ≤ 8/10 := by
  obtain ⟨hs,hsn⟩ := true_size i s near
  obtain ⟨hz,hz',hzn⟩ := compact_center_size i
  have ha : (73205080756887:ℝ)/100000000000000 ≤ alpha ∧
    alpha ≤ (73205080756889:ℝ)/100000000000000 := OMA.A079411.CenterCert.alpha_bounds
  have cutA : -Real.log (1/2:ℝ) ≤ 11/10 := by
    have h := u_bounds
    rw [one_div,Real.log_inv,neg_neg]
    have := (abs_le.mp h).1; norm_num [qu] at this; linarith
  have cutB : -Real.log (alpha/2) ≤ 11/10 := by
    have h := (abs_le.mp v_bounds).1; norm_num [qv] at h
    rw [show OMA.A079411.CenterCert.alpha=alpha from rfl] at h; linarith
  have hiB (L : ℕ) (hL : 366026 ≤ L) (n : ℕ) (hn : n ∈ Ico L 1000000) := cellRight_bounds (hL.trans (mem_Ico.mp hn).1) (mem_Ico.mp hn).2
  have h1 := short_window base cellRight hs hsn hz (by linarith) hzn near (by norm_num : (36/100:ℝ) ≤ 1/2)
    cutA (L := 500000) (by decide) (by norm_num) (by norm_num) (hiB _ (by decide))
  have h2 := short_window base cellRight hs hsn hz (by linarith) hzn near (by linarith : (36/100:ℝ) ≤ alpha/2)
    cutB (L := 366026) (by decide) (by push_cast;linarith) (by push_cast;linarith) (hiB _ (by decide))
  rw [bins_decompose i]
  rw [show ∀ a b c d : ℂ, (alpha:ℂ)*a+b-((alpha:ℂ)*c+d)=(alpha:ℂ)*(a-c)+(b-d) by intros;ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos alpha_pos]
  change ‖_ - windowSum _ _ _‖ ≤ _ at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left h1 alpha_pos.le]

theorem normalizedWindow_blocks (base : originBase) (i : Fin 3) (s : ℂ)
    (near : ‖s-compactCenter i‖ ≤ 1/100000) :
    ‖normalizedWindow s -
       ∑ k ∈ Finset.range 311, realBlock i (binRow k).left (binRow k).right (binRow k).totals.atIndex‖ ≤ 8/10 := by
  rw [normalizedWindow_scaled]
  exact aggregate_approx base i s near

end A079411
end

-- Disproof
section
open A079411 OMA.A079411.CenterCert

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a079411.main) := by
  intro conjecture
  obtain ⟨C,hC⟩ := conjecture f ⟨f_one, recurrence⟩
  have logBound (n : ℕ) (hn : 2 ≤ n) : |err n / Real.log n| ≤ C := by
    simpa only [err,_root_.A079411.alpha,mul_comm (Real.sqrt 3-1)] using hC n hn
  obtain ⟨s,hs⟩ := compact_roots
  have near (i : Fin 3) := (hs i).2.1
  exact contradiction_of_blocks C logBound s (fun i => (hs i).1) near (fun i => normalizedWindow_blocks OMA.A079411.Compact.allFiniteBounds.1 i (s i) (near i))
end
