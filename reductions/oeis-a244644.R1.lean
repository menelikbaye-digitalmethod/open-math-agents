import OMAStatements.S_oeis_a244644

/-!
# A two-sided transition test for the Archimedes iteration

Write C = π³/108, b = π²/90 and z = 4^k. For E = upp(k) − π we prove
C < E(z − b) and E(z − b − (π²/36)²/(350z)) < C. They follow from
a rational comparison for tan and the mean value theorem applied to arctan.
The original conjecture follows from two explicit power-separation estimates.
DomTheDeveloper (desk note 582589) identified the intercept and the earlier
one-sided 1/9 window. The two-sided enclosure below also certifies when a
candidate crossing is too early. Credit: @cellwithdeath.
-/
namespace OMA.R_oeis_a244644_R1
private theorem harmonic_half {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hlt : 2*t < Real.pi/2) :
    2 * (s * Real.tan (2*t)) * (s * Real.sin (2*t)) /
      (s * Real.tan (2*t) + s * Real.sin (2*t)) = (2*s)*Real.tan t := by
  have hp := Real.pi_pos
  have hc := Real.cos_pos_of_mem_Ioo (x := t) (show t ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,by linarith⟩)
  have hc2 := Real.cos_pos_of_mem_Ioo (x := 2*t) (show 2*t ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,hlt⟩)
  have hsin := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2*t by linarith) (by linarith : 2*t < Real.pi)
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  apply (div_eq_iff (by positivity)).2
  field_simp [hc.ne', hc2.ne']
  rw [Real.sin_two_mul, Real.cos_two_mul]
  ring

private theorem geometric_half {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hlt : 2*t < Real.pi/2) :
    Real.sqrt (((2*s)*Real.tan t)*(s*Real.sin (2*t))) = (2*s)*Real.sin t := by
  have hp := Real.pi_pos
  have hc := Real.cos_pos_of_mem_Ioo (x := t) (show t ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,by linarith⟩)
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht (by linarith : t < Real.pi)
  rw [Real.tan_eq_sin_div_cos,Real.sin_two_mul]
  have he : 2*s*(Real.sin t / Real.cos t)*(s*(2*Real.sin t*Real.cos t)) = ((2*s)*Real.sin t)^2 := by field_simp
  rw [he,Real.sqrt_sq (by positivity)]

open OMA.S_oeis_a244644

theorem polygon_formula (k : ℕ) : pairSeq k =
    ((6*(2:ℝ)^k)*Real.tan (Real.pi/(6*2^k)),
     (6*(2:ℝ)^k)*Real.sin (Real.pi/(6*2^k))) := by
  induction k with
  | zero =>
    simp only [pairSeq, Function.iterate_zero_apply, pow_zero, mul_one, Real.tan_pi_div_six, Real.sin_pi_div_six, Prod.mk.injEq]
    constructor
    · have hp : Real.sqrt 3 ≠ 0 := by positivity
      field_simp; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    · norm_num
  | succ k ih =>
    let s : ℝ := 6*2^k
    let t : ℝ := Real.pi/(2*s)
    have hs : 0 < s := by dsimp [s]; positivity
    have ht : 0 < t := by dsimp [t]; positivity
    have h6 : 6 ≤ s := by dsimp [s]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)]
    have hold : Real.pi / (6*2^k) = 2*t := by dsimp [t,s]; ring
    have hlt : 2*t < Real.pi/2 := by
      rw [← hold]; change Real.pi/s < Real.pi/2
      exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
    have hnew : (6:ℝ)*2^(k+1) = 2*s := by dsimp [s]; ring
    have hstep : pairSeq (k+1) = step (pairSeq k) := Function.iterate_succ_apply' _ _ _
    rw [hstep, ih, hold, hnew]
    change step (s*Real.tan (2*t), s*Real.sin (2*t)) = ((2*s)*Real.tan t,(2*s)*Real.sin t)
    unfold step
    simp only [harmonic_half hs ht hlt, geometric_half hs ht hlt]


/-- Residual in the differential equation of the tangent. -/
theorem residual (c t : ℝ) (h : 1 - c * t ^ 2 ≠ 0) :
    (1 - c * t ^ 2)^2 * (1 + ((t + t^3 / (3*(1-c*t^2))))^2 - deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t) =
      t^4 * ((3*c-1)^2 * t^2 - 15*c + 6) / 9 := by
  have den : 3 * (1-c*t^2) ≠ 0 := mul_ne_zero (by norm_num) h
  have hd := (hasDerivAt_id t).add (((hasDerivAt_id t).pow 3).div
    ((hasDerivAt_const t (3:ℝ)).mul ((hasDerivAt_const t (1:ℝ)).sub
      ((hasDerivAt_const t c).mul ((hasDerivAt_id t).pow 2)))) den)
  change (1 - c * t ^ 2)^2 * (1 + ((t + t^3 / (3*(1-c*t^2))))^2 - _) = _
  rw [show deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t = _ from hd.deriv]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
  field_simp [h]; ring

theorem lower_residual_positive (t : ℝ) (ht : 0 < t) :
    0 < t^4 * ((3*(2/5:ℝ)-1)^2 * t^2 - 15*(2/5:ℝ) + 6) / 9 := by
  ring_nf
  positivity

theorem upper_residual_negative (x t : ℝ) (ht : 0 < t) (htx : t ≤ x)
    (hx : x ≤ Real.pi / 6) :
    t^4 * ((3*(2/5+x^2/350)-1)^2*t^2 - 15*(2/5+x^2/350)+6)/9 < 0 := by
  have hp := Real.pi_lt_d2
  have hx0 : 0 < x := lt_of_lt_of_le ht htx
  have hx1 : x < 0.53 := by linarith
  have xbound : x^2 < (0.53:ℝ)^2 := by nlinarith [mul_pos (sub_pos.mpr hx1) (show 0 < 0.53 + x by linarith)]
  have coeffUp : 3*(2/5+x^2/350)-1 < (0.203:ℝ) := by linarith
  have coeffPos : 0 ≤ 3*(2/5+x^2/350)-1 := by nlinarith [sq_nonneg x]
  have coeffSq : (3*(2/5+x^2/350)-1)^2 < (15/350:ℝ) := by
    nlinarith [mul_pos (sub_pos.mpr coeffUp) (show 0 < 0.203+(3*(2/5+x^2/350)-1) by linarith)]
  have mulLt := mul_lt_mul_of_pos_right coeffSq (sq_pos_of_pos ht)
  have sqLe : t^2 ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr htx) (show 0 ≤ x+t by linarith)]
  have sign : (3*(2/5+x^2/350)-1)^2*t^2 - 15*(2/5+x^2/350)+6 < 0 := by linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos ht _) sign) (by norm_num)


private theorem denom_pos {x t c : ℝ} (hx : x ≤ Real.pi/6) (ht : t ∈ Set.Icc 0 x)
    (hc : c ≤ 2/5+x^2/350) : 0 < 1-c*t^2 := by
  have hx0 := ht.1.trans ht.2
  have hx1 : x < 1 := by linarith [Real.pi_lt_d2]
  have hxs : x^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hx1) (by linarith : 0 < 1+x)]
  have hts : t^2 ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (add_nonneg ht.1 hx0)]
  have hle := mul_le_mul_of_nonneg_right (show c ≤ 1 by linarith) (sq_nonneg t)
  linarith

private theorem endpoint_slope {x c : ℝ} (hx : 0 < x) (hpi : x ≤ Real.pi/6)
    (hc : c ≤ 2/5+x^2/350) : ∃ t ∈ Set.Ioo 0 x,
      deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t / (1+((t + t^3 / (3*(1-c*t^2))))^2) = Real.arctan ((x + x^3 / (3*(1-c*x^2)))) / x := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 x) : DifferentiableAt ℝ (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t := by
    fun_prop (disch := exact mul_ne_zero (by norm_num) (denom_pos hpi ht hc).ne')
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun t => Real.arctan ((t + t^3 / (3*(1-c*t^2)))))
    (fun t => deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t / (1+((t + t^3 / (3*(1-c*t^2))))^2)) hx
    (fun t ht => (Real.continuous_arctan.continuousAt.comp (hd t ht).continuousAt).continuousWithinAt)
    (fun t ht => by rw [div_eq_inv_mul]; exact
      (Real.hasDerivAt_arctan' ((t + t^3 / (3*(1-c*t^2))))).comp t (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt)
  exact ⟨t, ht, by simpa using he⟩

theorem tangent_envelope {x : ℝ} (hx : 0 < x) (hpi : x ≤ Real.pi/6) :
    (x + x^3 / (3*(1-(2/5)*x^2))) < Real.tan x ∧ Real.tan x < (x + x^3 / (3*(1-(2/5+x^2/350)*x^2))) := by
  have hat := Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi/2) < x) (by linarith [Real.pi_pos] : x < Real.pi/2)
  constructor
  · let c : ℝ := 2/5
    have hc : c ≤ 2/5+x^2/350 := by dsimp [c]; nlinarith [sq_nonneg x]
    obtain ⟨t, ht, he⟩ := endpoint_slope hx hpi hc
    have hR := residual c t (denom_pos hpi ⟨ht.1.le,ht.2.le⟩ hc).ne'
    have hs := lower_residual_positive t ht.1
    have hp : 0 < (1-c*t^2)^2*(1+((t + t^3 / (3*(1-c*t^2))))^2-deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t) := hR.trans_gt hs
    have hh := pos_of_mul_pos_right hp (sq_nonneg _)
    have hr : deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t / (1+((t + t^3 / (3*(1-c*t^2))))^2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    apply Real.arctan_lt_arctan_iff.mp
    rw [hat]; exact (div_lt_one hx).mp (he ▸ hr)
  · let c : ℝ := 2/5+x^2/350
    obtain ⟨t, ht, he⟩ := endpoint_slope (c:=c) hx hpi le_rfl
    have hR := residual c t (denom_pos hpi ⟨ht.1.le,ht.2.le⟩ (c:=c) le_rfl).ne'
    have hs := upper_residual_negative x t ht.1 ht.2.le hpi
    have hp : (1-c*t^2)^2*(1+((t + t^3 / (3*(1-c*t^2))))^2-deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t) < 0 := hR.trans_lt hs
    have hh := neg_of_mul_neg_right hp (sq_nonneg _)
    have hr : 1 < deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t / (1+((t + t^3 / (3*(1-c*t^2))))^2) := (one_lt_div (by positivity)).2 (by linarith)
    apply Real.arctan_lt_arctan_iff.mp
    rw [hat]; exact (one_lt_div hx).mp (he ▸ hr)


private theorem model_scaled {s x z c : ℝ} (hx : s*x = Real.pi)
    (hz : z*x^2 = Real.pi^2/36) (hd : 1-c*x^2 ≠ 0) :
    (s*(x + x^3 / (3*(1-c*x^2)))-Real.pi) * (z-c*(Real.pi^2/36)) = Real.pi^3/108 := by
  have hfac : z-c*(Real.pi^2/36) = z*(1-c*x^2) := by rw [← hz]; ring
  calc
    _ = (s*x^3 / (3*(1-c*x^2))) * (z*(1-c*x^2)) := by rw [hfac,←hx]; ring
    _ = (s*x)*(z*x^2)/3 := by
      generalize h : 1-c*x^2 = u at hd ⊢
      field_simp
    _ = _ := by rw [hx,hz]; ring

/-- A two-sided error estimate for the actual perimeter defined by the recurrence. -/
theorem error_products (k : ℕ) :
    (Real.pi^3/108 < (upp k-Real.pi) * ((4:ℝ)^k-Real.pi^2/90)) ∧
    ((upp k-Real.pi) * ((4:ℝ)^k-Real.pi^2/90-(Real.pi^2/36)^2/(350*(4:ℝ)^k)) < Real.pi^3/108) ∧
    0 < upp k-Real.pi := by
  let s : ℝ := 6*2^k
  let x : ℝ := Real.pi/s
  let z : ℝ := 4^k
  let q : ℝ := Real.pi^2/36
  let c : ℝ := 2/5+x^2/350
  have hs : 0 < s := by dsimp [s]; positivity
  have h6 : 6 ≤ s := by dsimp [s]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)]
  have hx : 0 < x := by dsimp [x]; positivity
  have hpi : x ≤ Real.pi/6 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h6
  have hz : 0 < z := by dsimp [z]; positivity
  have hsx : s*x = Real.pi := by dsimp [x]; field_simp
  have hzx : z*x^2 = q := by
    dsimp [z,x,s,q]; rw [show (4:ℝ)^k = ((2:ℝ)^k)^2 by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num]
    field_simp; norm_num
  have hc : (2:ℝ)/5 ≤ c := by dsimp [c]; nlinarith [sq_nonneg x]
  have hh := tangent_envelope hx hpi
  have hu : upp k = s*Real.tan x := congrArg Prod.fst (polygon_formula k)
  have eq1 := model_scaled (c:=(2:ℝ)/5) hsx hzx (denom_pos hpi ⟨hx.le, le_rfl⟩ hc).ne'
  have eq2 := model_scaled (c:=c) hsx hzx (denom_pos hpi ⟨hx.le, le_rfl⟩ (c:=c) le_rfl).ne'
  have p1 : 0 < z-2/5*q := by
    have iden : z-2/5*q = z*(1-2/5*x^2) := by rw [←hzx]; ring
    rw [iden]; exact mul_pos hz (denom_pos hpi ⟨hx.le,le_rfl⟩ hc)
  have p2 : 0 < z-c*q := by
    have iden : z-c*q = z*(1-c*x^2) := by rw [←hzx]; ring
    rw [iden]; exact mul_pos hz (denom_pos hpi ⟨hx.le,le_rfl⟩ (c:=c) le_rfl)
  have e1 := mul_lt_mul_of_pos_right (sub_lt_sub_right (mul_lt_mul_of_pos_left hh.1 hs) Real.pi) p1
  have e2 := mul_lt_mul_of_pos_right (sub_lt_sub_right (mul_lt_mul_of_pos_left hh.2 hs) Real.pi) p2
  change _ < (s*Real.tan x-Real.pi)*(z-2/5*(Real.pi^2/36)) at e1
  rw [eq1] at e1
  change _ < (s*(x + x^3 / (3*(1-c*x^2)))-Real.pi)*(z-c*(Real.pi^2/36)) at e2
  rw [eq2] at e2
  have hd1 : 2/5*q = Real.pi^2/90 := by dsimp [q]; ring
  have hd2 : c*q = Real.pi^2/90 + q^2/(350*z) := by
    rw [←hd1]; dsimp [c]; field_simp; nlinarith [congrArg (fun u : ℝ => u*q) hzx]
  change Real.pi^3/108 < (s*Real.tan x-Real.pi)*(z-2/5*q) at e1
  change (s*Real.tan x-Real.pi)*(z-c*q) < Real.pi^3/108 at e2
  have hpos : 0 < s*Real.tan x-Real.pi := pos_of_mul_pos_left (lt_trans (by positivity : 0 < Real.pi^3/108) e1) p1.le
  rw [hd1] at e1
  rw [hd2,←sub_sub] at e2
  rw [hu]; exact ⟨e1,e2,hpos⟩


open OMA.S_oeis_a244644

private theorem intercept_interval :
    0.08554 ≤ 3 * Real.log (Real.pi/3) / Real.log 4 ∧
    3 * Real.log (Real.pi/3) / Real.log 4 ≤ 0.10264 := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hp : 0 < Real.pi/3 := by positivity
  have hl : 4 < (Real.pi / 3)^33 := calc
    (4:ℝ) < (3.14/3)^33 := by norm_num
    _ ≤ _ := by gcongr; exact Real.pi_gt_d2.le
  have hh : (Real.pi / 3)^30 < 4 := calc
    _ ≤ ((3.1416:ℝ)/3)^30 := by gcongr; exact Real.pi_lt_d4.le
    _ < 4 := by norm_num
  have hL := (Real.log_lt_log_iff (by norm_num) (pow_pos hp 33)).2 hl
  have hU := (Real.log_lt_log_iff (pow_pos hp 30) (by norm_num)).2 hh
  rw [Real.log_pow] at hL hU
  constructor
  · apply (le_div_iff₀ h4).2; linarith
  · apply (div_le_iff₀ h4).2; linarith

private theorem floor_bracket (n : ℕ) :
    let c := 3 * Real.log (Real.pi/3) / Real.log 4
    let k := ⌊(n:ℝ) * Real.log 10 / Real.log 4 + c⌋₊
    (4:ℝ)^k ≤ 4*(Real.pi^3/108)*10^n ∧ (Real.pi^3/108)*10^n < (4:ℝ)^k := by
  dsimp only
  let c := 3 * Real.log (Real.pi/3) / Real.log 4
  let u := (n:ℝ) * Real.log 10 / Real.log 4 + c
  let k := ⌊u⌋₊
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hc : 0 ≤ c := (by norm_num : (0:ℝ) ≤ 0.08554).trans intercept_interval.1
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hm : u * Real.log 4 = Real.log (4*(Real.pi^3/108)*10^n) := by
    rw [show 4*(Real.pi^3/108)*(10:ℝ)^n = (Real.pi/3)^3*10^n by ring,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    dsimp [u,c]; field_simp; ring
  have hk : (k:ℝ) ≤ u := Nat.floor_le hu
  have hku : u < (k:ℝ)+1 := Nat.lt_floor_add_one _
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [← hm,Real.log_pow]
    exact mul_le_mul_of_nonneg_right hk h4.le
  · have hh : 4*(Real.pi^3/108)*(10:ℝ)^n < 4^(k+1) := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [← hm,Real.log_pow,Nat.cast_add_one]
      exact mul_lt_mul_of_pos_right hku h4
    rw [pow_succ (4:ℝ) k] at hh
    change Real.pi^3/108*(10:ℝ)^n < (4:ℝ)^k
    linarith


/-- No dyadic power lies in the region in which one additional polygon step is forced. -/
def H1 : Prop := ∀ n k : ℕ, Real.pi^3/108*(10:ℝ)^n < 4^k →
    Real.pi^2/90 < (4:ℝ)^k - Real.pi^3/108*10^n

/-- Separation of the shifted boundary, at a precision inversely proportional to 4^k. -/
def H2 : Prop := ∀ n k : ℕ, Real.pi^3/108*(10:ℝ)^n < 4^k →
    (Real.pi^2/36)^2/(350*(4:ℝ)^k) ≤ |(4:ℝ)^k - Real.pi^3/108*10^n - Real.pi^2/90|

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a244644.main := by
  intro h1 h2
  refine ⟨3*Real.log (Real.pi/3)/Real.log 4, intercept_interval.1, intercept_interval.2, ?_⟩
  intro n
  let k := ⌊(n:ℝ)*Real.log 10/Real.log 4 + 3*Real.log (Real.pi/3)/Real.log 4⌋₊
  let C := Real.pi^3/108
  let b := Real.pi^2/90
  let t := (10:ℝ)^n
  let z := (4:ℝ)^k
  let d := (Real.pi^2/36)^2/(350*z)
  have hC : 0 < C := by dsimp [C]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨hlo,hhi⟩ := floor_bracket n
  change z ≤ 4*C*t at hlo
  change C*t < z at hhi
  have hf : b < z-C*t := h1 n k hhi
  have hn : d ≤ |z-C*t-b| := h2 n k hhi
  rw [abs_of_pos (sub_pos.mpr hf)] at hn
  have hmargin : C*t ≤ z-b-d := by linarith
  have hP := error_products k
  let E := upp k-Real.pi
  have hneg : E*(z-b-d) < C := hP.2.1
  have hE : 0 < E := hP.2.2
  have hm := mul_le_mul_of_nonneg_left hmargin hE.le
  have hfast : E < 1/t := by
    apply (lt_div_iff₀ ht).2
    by_contra! h
    have h' := mul_le_mul_of_nonneg_left h hC.le
    nlinarith only [hneg,hm,h']
  let good : Set ℕ := {j | upp j - Real.pi < 1/t}
  have hkg : k ∈ good := hfast
  have hcand : sInf good ∈ good := Nat.sInf_mem ⟨k,hkg⟩
  change sInf good = k
  apply le_antisymm (Nat.sInf_le hkg)
  by_contra! hj
  let j := sInf good
  have hstep : (4:ℝ)^(j+1) ≤ 4^k := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ (4:ℝ) j] at hstep
  change (4:ℝ)^j * 4 ≤ z at hstep
  have hsmall : (4:ℝ)^j ≤ C*t := by linarith
  let e := upp j-Real.pi
  have he : 0 < e := (error_products j).2.2
  have hl : C < e*((4:ℝ)^j-b) := (error_products j).1
  have hbad : e*t < 1 := (lt_div_iff₀ ht).1 (show e < 1/t from hcand)
  have ha := mul_lt_mul_of_pos_left hbad hC
  have hh := mul_le_mul_of_nonneg_left hsmall he.le
  nlinarith only [ha,hh,hl,mul_pos he hb]

end OMA.R_oeis_a244644_R1
