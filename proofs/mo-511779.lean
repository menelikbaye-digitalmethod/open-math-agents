import OMAStatements.S_mo_511779
import Mathlib



namespace OMA.P_mo_511779

open OMA.S_mo_511779
open Real

noncomputable def hr_S (j : ℕ) (s : ℝ) : ℝ :=
  ∑' m : ℕ, ((m:ℝ) + 1) ^ (2 * j) * Real.exp (-((m:ℝ) + 1) ^ 2 * s)

lemma hr_summ (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable (fun m : ℕ => ((m:ℝ) + 1) ^ k * Real.exp (-((m:ℝ) + 1) ^ 2 * s)) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul k hs)
  refine h.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
  push_cast
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have : (0:ℝ) ≤ m := m.cast_nonneg
  nlinarith [mul_nonneg hs.le (mul_nonneg this (by linarith : (0:ℝ) ≤ m + 1))]

lemma hr_hasDerivAt_S (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (hr_S j) (-hr_S (j+1) t) t := by
  have key := hasDerivAt_tsum_of_isPreconnected
    (g := fun (m:ℕ) (y:ℝ) => ((m:ℝ) + 1) ^ (2 * j) * Real.exp (-((m:ℝ) + 1) ^ 2 * y))
    (g' := fun (m:ℕ) (y:ℝ) => ((m:ℝ) + 1) ^ (2 * j) *
      (Real.exp (-((m:ℝ) + 1) ^ 2 * y) * (-((m:ℝ) + 1) ^ 2 * 1)))
    (u := fun m : ℕ => ((m:ℝ) + 1) ^ (2 * (j+1)) * Real.exp (-((m:ℝ) + 1) ^ 2 * (t/2)))
    (t := Set.Ioi (t/2)) (y₀ := t) (y := t)
    (hr_summ _ (by linarith)) isOpen_Ioi isPreconnected_Ioi
    (fun m y _ => (((hasDerivAt_id' y).const_mul (-((m:ℝ) + 1) ^ 2)).exp.const_mul
      (((m:ℝ) + 1) ^ (2 * j))))
    (fun m y hy => by
      have hy' : t / 2 < y := hy
      have e : ((m:ℝ) + 1) ^ (2 * j) *
          (Real.exp (-((m:ℝ) + 1) ^ 2 * y) * (-((m:ℝ) + 1) ^ 2 * 1)) =
          -(((m:ℝ) + 1) ^ (2 * (j+1)) * Real.exp (-((m:ℝ) + 1) ^ 2 * y)) := by ring
      rw [e, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have : (0:ℝ) ≤ ((m:ℝ) + 1) ^ 2 := by positivity
      nlinarith)
    (by simp only [Set.mem_Ioi]; linarith) (hr_summ _ ht) (by simp only [Set.mem_Ioi]; linarith)
  have e2 : (∑' m : ℕ, ((m:ℝ) + 1) ^ (2 * j) *
      (Real.exp (-((m:ℝ) + 1) ^ 2 * t) * (-((m:ℝ) + 1) ^ 2 * 1))) = -hr_S (j+1) t := by
    unfold hr_S
    rw [← tsum_neg]
    congr 1
    funext m
    ring
  rw [← e2]
  exact key

lemma hr_int_conv {c : ℝ} (hc : 0 < c) :
    ∑' n : ℤ, Real.exp (-c * (n:ℝ) ^ 2) = 1 + 2 * hr_S 0 c := by
  have hev : Function.Even (fun n : ℤ => Real.exp (-c * (n:ℝ) ^ 2)) := by
    intro n; simp
  have h0 : Summable (fun n : ℕ => Real.exp (-c * (n:ℝ) ^ 2)) := by
    rw [← summable_nat_add_iff 1]
    refine (hr_summ 0 hc).congr (fun m => ?_)
    push_cast
    ring_nf
  have hsum : Summable (fun n : ℤ => Real.exp (-c * (n:ℝ) ^ 2)) := by
    apply Summable.of_nat_of_neg_add_one
    · simpa using h0
    · rw [← summable_nat_add_iff 1] at h0
      refine h0.congr (fun m => ?_)
      push_cast
      ring_nf
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hev hsum,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => Real.exp (-c * ((n:ℤ):ℝ) ^ 2))]
  unfold hr_S
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, nsmul_eq_mul, Nat.cast_ofNat, pow_zero, one_mul]
  congr 2
  congr 1
  funext m
  push_cast
  ring_nf

lemma hr_theta {s : ℝ} (hs : 0 < s) :
    1 + 2 * hr_S 0 s = √π * (√s)⁻¹ * (1 + 2 * hr_S 0 (π ^ 2 / s)) := by
  have hps : 0 < s / π := div_pos hs pi_pos
  have h := Real.tsum_exp_neg_mul_int_sq hps
  have e1 : ∀ n : ℤ, -π * (s / π) * (n:ℝ) ^ 2 = -s * (n:ℝ) ^ 2 := by
    intro n; field_simp
  have e2 : ∀ n : ℤ, -π / (s / π) * (n:ℝ) ^ 2 = -(π ^ 2 / s) * (n:ℝ) ^ 2 := by
    intro n; field_simp
  simp_rw [e1, e2] at h
  rw [hr_int_conv hs, hr_int_conv (by positivity)] at h
  rw [h, ← Real.sqrt_eq_rpow, Real.sqrt_div' _ pi_pos.le]
  have : 0 < √s := Real.sqrt_pos.mpr hs
  have : 0 < √π := Real.sqrt_pos.mpr pi_pos
  field_simp

noncomputable def hr_F (s : ℝ) : ℝ := √π * (√s)⁻¹ * (1 + 2 * hr_S 0 (π ^ 2 * s⁻¹))

noncomputable def hr_Fd (s : ℝ) : ℝ := √π * (√s)⁻¹ * s⁻¹ *
  (-(1/2) - hr_S 0 (π ^ 2 * s⁻¹) + 2 * (π ^ 2 * s⁻¹) * hr_S 1 (π ^ 2 * s⁻¹))

noncomputable def hr_Fdd (s : ℝ) : ℝ := √π * (√s)⁻¹ * (s ^ 2)⁻¹ *
  (3/4 + 3/2 * hr_S 0 (π ^ 2 * s⁻¹) - 6 * (π ^ 2 * s⁻¹) * hr_S 1 (π ^ 2 * s⁻¹) +
    2 * (π ^ 2 * s⁻¹) ^ 2 * hr_S 2 (π ^ 2 * s⁻¹))

lemma hr_F_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt hr_F (hr_Fd s) s := by
  have hpa : 0 < π ^ 2 * s⁻¹ := by positivity
  have ha : HasDerivAt (fun y : ℝ => π ^ 2 * y⁻¹) (π ^ 2 * (-(s ^ 2)⁻¹)) s :=
    (hasDerivAt_inv hs.ne').const_mul _
  have h0 := (hr_hasDerivAt_S 0 hpa).comp s ha
  have hq := (Real.hasDerivAt_sqrt hs.ne').inv (Real.sqrt_ne_zero'.mpr hs)
  have := (hq.const_mul √π).mul ((h0.const_mul 2).const_add 1)
  refine this.congr_deriv ?_
  unfold hr_Fd
  simp only [Pi.inv_apply, Pi.mul_apply, Pi.add_apply, Function.comp_apply, zero_add,
    Nat.reduceAdd]
  generalize hr_S 0 (π ^ 2 * s⁻¹) = A0
  generalize hr_S 1 (π ^ 2 * s⁻¹) = A1
  set r := √s with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hs
  have hs2 : s = r ^ 2 := by rw [hr, Real.sq_sqrt hs.le]
  clear_value r
  subst hs2
  try simp only [← hr]
  field_simp
  ring

lemma hr_Fd_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt hr_Fd (hr_Fdd s) s := by
  have hpa : 0 < π ^ 2 * s⁻¹ := by positivity
  have ha : HasDerivAt (fun y : ℝ => π ^ 2 * y⁻¹) (π ^ 2 * (-(s ^ 2)⁻¹)) s :=
    (hasDerivAt_inv hs.ne').const_mul _
  have h0 := (hr_hasDerivAt_S 0 hpa).comp s ha
  have h1 := (hr_hasDerivAt_S 1 hpa).comp s ha
  have hq := (Real.hasDerivAt_sqrt hs.ne').inv (Real.sqrt_ne_zero'.mpr hs)
  have hi := hasDerivAt_inv hs.ne'
  have := ((hq.const_mul √π).mul hi).mul
    (((h0.const_sub (-(1/2))).add ((ha.const_mul 2).mul h1)))
  refine this.congr_deriv ?_
  unfold hr_Fdd
  simp only [Pi.inv_apply, Pi.mul_apply, Pi.add_apply, Function.comp_apply, zero_add,
    Nat.reduceAdd]
  generalize hr_S 0 (π ^ 2 * s⁻¹) = A0
  generalize hr_S 1 (π ^ 2 * s⁻¹) = A1
  generalize hr_S 2 (π ^ 2 * s⁻¹) = A2
  set r := √s with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hs
  have hs2 : s = r ^ 2 := by rw [hr, Real.sq_sqrt hs.le]
  clear_value r
  subst hs2
  try simp only [← hr]
  field_simp
  ring

lemma hr_theta' {s : ℝ} (hs : 0 < s) : 1 + 2 * hr_S 0 s = hr_F s := by
  rw [hr_theta hs, hr_F, div_eq_mul_inv]

lemma hr_S1_eq {s : ℝ} (hs : 0 < s) : hr_S 1 s = -hr_Fd s / 2 := by
  have h1 : HasDerivAt (fun y => 1 + 2 * hr_S 0 y) (2 * -hr_S (0+1) s) s :=
    ((hr_hasDerivAt_S 0 hs).const_mul 2).const_add 1
  have hev : (fun y => 1 + 2 * hr_S 0 y) =ᶠ[nhds s] hr_F := by
    filter_upwards [Ioi_mem_nhds hs] with y hy using hr_theta' hy
  have h2 := (hev.hasDerivAt_iff.mp h1)
  have := h2.unique (hr_F_deriv hs)
  simp only [zero_add] at this
  linarith

lemma hr_S2_eq {s : ℝ} (hs : 0 < s) : hr_S 2 s = hr_Fdd s / 2 := by
  have h1 := hr_hasDerivAt_S 1 hs
  have h2 : HasDerivAt (fun y => -hr_Fd y / 2) (-hr_Fdd s / 2) s :=
    (hr_Fd_deriv hs).neg.div_const 2
  have hev : hr_S 1 =ᶠ[nhds s] (fun y => -hr_Fd y / 2) := by
    filter_upwards [Ioi_mem_nhds hs] with y hy using hr_S1_eq hy
  have h3 := h2.congr_of_eventuallyEq hev
  have := h1.unique h3
  linarith

lemma hr_S_nonneg (j : ℕ) {s : ℝ} : 0 ≤ hr_S j s :=
  tsum_nonneg (fun m => by positivity)

lemma hr_S_ge (j : ℕ) {s : ℝ} (hs : 0 < s) : Real.exp (-s) ≤ hr_S j s := by
  have := (hr_summ (2 * j) hs).le_tsum 0 (fun m _ => by positivity)
  unfold hr_S
  simpa using this

lemma hr_nat_le_sq (m : ℕ) : (m:ℝ) ≤ (m:ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have : (1:ℝ) ≤ m := by exact_mod_cast h
    nlinarith

lemma hr_geom_bound {f : ℕ → ℝ} (hf : Summable f) {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hb : ∀ m, f m ≤ C * ρ ^ m) : ∑' m, f m ≤ C * (1 - ρ)⁻¹ := by
  have hg := (summable_geometric_of_lt_one hρ0 hρ1).mul_left C
  have := hf.tsum_le_tsum hb hg
  rwa [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1] at this

lemma hr_S_le_gen (j : ℕ) {s ρ : ℝ} (hs : 0 < s) (hρ : Real.exp (2 * j - 3 * s) ≤ ρ)
    (hρ1 : ρ < 1) : hr_S j s ≤ Real.exp (-s) * (1 - ρ)⁻¹ := by
  have hρ0 : 0 ≤ ρ := le_trans (Real.exp_pos _).le hρ
  refine hr_geom_bound (hr_summ (2 * j) hs) (Real.exp_pos _).le hρ0 hρ1 (fun m => ?_)
  have hm := hr_nat_le_sq m
  calc ((m:ℝ) + 1) ^ (2 * j) * Real.exp (-((m:ℝ) + 1) ^ 2 * s)
      ≤ Real.exp m ^ (2 * j) * Real.exp (-((m:ℝ) + 1) ^ 2 * s) := by
        gcongr
        linarith [Real.add_one_le_exp (m:ℝ)]
    _ = Real.exp (((2 * j : ℕ) : ℝ) * m + -((m:ℝ) + 1) ^ 2 * s) := by
        rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ Real.exp (-s + m * (2 * j - 3 * s)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr hm) hs.le]
    _ = Real.exp (-s) * Real.exp (2 * j - 3 * s) ^ m := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (-s) * ρ ^ m := by gcongr

lemma hr_S_le (j : ℕ) {s : ℝ} (hs : 0 < s) (hj : (2 * j : ℝ) + 1 ≤ 3 * s) :
    hr_S j s ≤ 2 * Real.exp (-s) := by
  have hr1 : Real.exp (2 * j - 3 * s) ≤ 1 / 2 := by
    have h1 : Real.exp (2 * j - 3 * s) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    rw [Real.exp_neg] at h1
    have : (Real.exp 1)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
    linarith
  have := hr_S_le_gen j hs hr1 (by norm_num)
  norm_num at this
  linarith

lemma hr_S2_off {t ρ : ℝ} (ht : 0 < t) (hρ : Real.exp (2 - 5 * t) ≤ ρ) (hρ1 : ρ < 1) :
    hr_S 2 t ≤ Real.exp (-t) + 16 * Real.exp (-4 * t) * (1 - ρ)⁻¹ := by
  have hρ0 : 0 ≤ ρ := le_trans (Real.exp_pos _).le hρ
  unfold hr_S
  rw [(hr_summ (2 * 2) ht).tsum_eq_zero_add]
  refine add_le_add (le_of_eq (by simp)) ?_
  refine hr_geom_bound ((summable_nat_add_iff 1).mpr (hr_summ (2 * 2) ht)) (by positivity) hρ0 hρ1
    (fun m => ?_)
  have hm := hr_nat_le_sq m
  push_cast
  calc ((m:ℝ) + 1 + 1) ^ (2 * 2) * Real.exp (-((m:ℝ) + 1 + 1) ^ 2 * t)
      = 16 * ((m:ℝ) / 2 + 1) ^ 4 * Real.exp (-((m:ℝ) + 1 + 1) ^ 2 * t) := by ring
    _ ≤ 16 * Real.exp ((m:ℝ) / 2) ^ 4 * Real.exp (-((m:ℝ) + 1 + 1) ^ 2 * t) := by
        gcongr
        exact Real.add_one_le_exp _
    _ = 16 * Real.exp (((4:ℕ):ℝ) * ((m:ℝ) / 2) + -((m:ℝ) + 1 + 1) ^ 2 * t) := by
        rw [Real.exp_add, Real.exp_nat_mul]; ring
    _ ≤ 16 * Real.exp (-4 * t + m * (2 - 5 * t)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr hm) ht.le]
    _ = 16 * Real.exp (-4 * t) * Real.exp (2 - 5 * t) ^ m := by
        rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    _ ≤ 16 * Real.exp (-4 * t) * ρ ^ m := by gcongr

lemma hr_exp74 : (5:ℝ) ≤ Real.exp (7/4) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 3/4 by norm_num)
  have e : Real.exp (7/4) = Real.exp 1 * Real.exp (3/4) := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith

lemma hr_exp94 : (9:ℝ) ≤ Real.exp (9/4) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.add_one_le_exp (1/4 : ℝ)
  have e : Real.exp (9/4) = Real.exp 1 * Real.exp 1 * Real.exp (1/4) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [e]
  have : (0:ℝ) < Real.exp 1 := Real.exp_pos _
  nlinarith

lemma hr_K_large {t : ℝ} (ht : 3/4 ≤ t) :
    hr_S 1 (4 * t) * hr_S 2 t < 4 * hr_S 2 (4 * t) * hr_S 1 t := by
  have ht0 : 0 < t := by linarith
  have h4t : 0 < 4 * t := by linarith
  have hρ1 : Real.exp (2 * ((1:ℕ):ℝ) - 3 * (4 * t)) ≤ 1/8 := by
    have h7 := Real.add_one_le_exp (7:ℝ)
    have : Real.exp (2 * ((1:ℕ):ℝ) - 3 * (4 * t)) ≤ Real.exp (-7) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    rw [Real.exp_neg] at this
    have : (Real.exp 7)⁻¹ ≤ 1/8 := by rw [inv_eq_one_div]; gcongr; linarith
    linarith
  have hA := hr_S_le_gen 1 h4t hρ1 (by norm_num)
  have hρ2 : Real.exp (2 - 5 * t) ≤ 1/5 := by
    have : Real.exp (2 - 5 * t) ≤ Real.exp (-(7/4)) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg] at this
    have : (Real.exp (7/4))⁻¹ ≤ 1/5 := by rw [inv_eq_one_div]; gcongr; exact hr_exp74
    linarith
  have hB := hr_S2_off ht0 hρ2 (by norm_num)
  have hG : Real.exp (-3 * t) ≤ 1/9 := by
    have : Real.exp (-3 * t) ≤ Real.exp (-(9/4)) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg] at this
    have : (Real.exp (9/4))⁻¹ ≤ 1/9 := by rw [inv_eq_one_div]; gcongr; exact hr_exp94
    linarith
  have e4 : Real.exp (-4 * t) = Real.exp (-t) * Real.exp (-3 * t) := by
    rw [← Real.exp_add]; ring_nf
  have hE1 : 0 < Real.exp (-t) := Real.exp_pos _
  have hE4 : 0 < Real.exp (-(4 * t)) := Real.exp_pos _
  have hE3 : 0 < Real.exp (-3 * t) := Real.exp_pos _
  have hB' : hr_S 2 t ≤ Real.exp (-t) * (29/9) := by
    have h54 : ((1:ℝ) - 1/5)⁻¹ = 5/4 := by norm_num
    rw [e4, h54] at hB
    nlinarith [mul_le_mul_of_nonneg_left hG hE1.le]
  have hA' : hr_S 1 (4 * t) ≤ Real.exp (-(4 * t)) * (8/7) := by
    norm_num at hA; linarith
  have hL1 := hr_S_ge 2 h4t
  have hL2 := hr_S_ge 1 ht0
  have h0 := hr_S_nonneg 1 (s := 4 * t)
  have h0' := hr_S_nonneg 2 (s := t)
  calc hr_S 1 (4 * t) * hr_S 2 t ≤ (Real.exp (-(4 * t)) * (8/7)) * (Real.exp (-t) * (29/9)) :=
        mul_le_mul hA' hB' h0' (by positivity)
    _ < 4 * Real.exp (-(4 * t)) * Real.exp (-t) := by nlinarith [mul_pos hE4 hE1]
    _ ≤ 4 * hr_S 2 (4 * t) * hr_S 1 t := by
        nlinarith [mul_le_mul hL1 hL2 hE1.le (hr_S_nonneg 2 (s := 4 * t))]

lemma hr_h_ge {x : ℝ} (hx : 3/2 ≤ x) :
    x * (x - 3/2) * Real.exp (-x) ≤ x ^ 2 * hr_S 2 x - 3/2 * x * hr_S 1 x := by
  have hx0 : 0 < x := by linarith
  have hs2 := (hr_summ (2 * 2) hx0).mul_left (x ^ 2)
  have hs1 := (hr_summ (2 * 1) hx0).mul_left (3/2 * x)
  have e : x ^ 2 * hr_S 2 x - 3/2 * x * hr_S 1 x = ∑' m : ℕ,
      (x ^ 2 * (((m:ℝ) + 1) ^ (2 * 2) * Real.exp (-((m:ℝ) + 1) ^ 2 * x)) -
        3/2 * x * (((m:ℝ) + 1) ^ (2 * 1) * Real.exp (-((m:ℝ) + 1) ^ 2 * x))) := by
    rw [hs2.tsum_sub hs1, tsum_mul_left, tsum_mul_left]; rfl
  rw [e]
  refine le_trans (le_of_eq ?_) ((hs2.sub hs1).le_tsum 0 (fun m _ => ?_))
  · simp; ring
  · have hk : (1:ℝ) ≤ ((m:ℝ) + 1) ^ 2 := by
      have : (0:ℝ) ≤ m := m.cast_nonneg
      nlinarith
    have h3 : 0 ≤ x * ((m:ℝ) + 1) ^ 2 - 3/2 := by nlinarith
    have : x ^ 2 * (((m:ℝ) + 1) ^ (2 * 2) * Real.exp (-((m:ℝ) + 1) ^ 2 * x)) -
        3/2 * x * (((m:ℝ) + 1) ^ (2 * 1) * Real.exp (-((m:ℝ) + 1) ^ 2 * x)) =
        x * ((m:ℝ) + 1) ^ 2 * Real.exp (-((m:ℝ) + 1) ^ 2 * x) *
          (x * ((m:ℝ) + 1) ^ 2 - 3/2) := by ring
    rw [this]
    positivity

lemma hr_prod_bound {p q P Q : ℝ} (hp : |p| ≤ P) (hq : |q| ≤ Q) :
    -(P * Q) ≤ p * q ∧ p * q ≤ P * Q := by
  have h : |p * q| ≤ P * Q := by
    rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)
  exact abs_le.mp h

lemma hr_poly_final {x G : ℝ} (hx : 13/4 ≤ x) (hG0 : 0 ≤ G) (hG : G * x ^ 6 ≤ 720/729) :
    G * (8 * x ^ 2 + 2 * (80 * x + 145)) < 1/4 * x * (x - 3/2) := by
  have hx0 : 0 < x := by linarith
  have hx5 : (13/4 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx 5
  have hq : 0 ≤ x ^ 2 * (x - 3/2) := by
    have : 0 ≤ x - 3/2 := by linarith
    positivity
  have h1 : (720/729) * (8 * x ^ 2 + 2 * (80 * x + 145)) < 1/4 * x * (x - 3/2) * x ^ 6 := by
    have := mul_le_mul_of_nonneg_right hx5 hq
    nlinarith
  have hP : 0 ≤ 8 * x ^ 2 + 2 * (80 * x + 145) := by positivity
  have h2 : G * (8 * x ^ 2 + 2 * (80 * x + 145)) * x ^ 6 < 1/4 * x * (x - 3/2) * x ^ 6 := by
    have := mul_le_mul_of_nonneg_right hG hP
    nlinarith
  exact lt_of_mul_lt_mul_right h2 (by positivity)

lemma hr_exp_x2 {x : ℝ} (hx0 : 0 ≤ x) : Real.exp (-x) * x ^ 2 ≤ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx0
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-x)).le
  nlinarith [Real.exp_pos (-x)]

lemma hr_exp_x6 {x : ℝ} (hx0 : 0 ≤ x) : Real.exp (-(3 * x)) * x ^ 6 ≤ 720/729 := by
  have h1 := Real.pow_div_factorial_le_exp (3 * x) (by linarith) 6
  have h2 : Real.exp (-(3 * x)) * Real.exp (3 * x) = 1 := by rw [← Real.exp_add]; simp
  have h6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [h6] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(3 * x))).le
  have e : Real.exp (-(3 * x)) * ((3 * x) ^ 6 / 720) = Real.exp (-(3 * x)) * x ^ 6 * (729/720) := by
    ring
  rw [e, h2] at h3
  linarith

lemma hr_Q_bound {x E : ℝ} (hx : 13/4 ≤ x) (hE0 : 0 ≤ E) (hEx : E * x ^ 2 ≤ 2) :
    E * (80 * x ^ 3 + 130 * x ^ 2 + 45 * x + 3) ≤ 2 * (80 * x + 145) := by
  have h1 : 80 * x ^ 3 + 130 * x ^ 2 + 45 * x + 3 ≤ x ^ 2 * (80 * x + 145) := by
    have : 45 * x + 3 ≤ 15 * x ^ 2 := by nlinarith
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hE0
  have h3 := mul_le_mul_of_nonneg_right hEx (show (0:ℝ) ≤ 80 * x + 145 by linarith)
  calc E * (80 * x ^ 3 + 130 * x ^ 2 + 45 * x + 3) ≤ E * (x ^ 2 * (80 * x + 145)) := h2
    _ = E * x ^ 2 * (80 * x + 145) := by ring
    _ ≤ 2 * (80 * x + 145) := h3

lemma hr_key_num {x E G : ℝ} (hx : 13/4 ≤ x) (hE0 : 0 < E) (hG0 : 0 < G)
    (hEx : E * x ^ 2 ≤ 2) (hGx : G * x ^ 6 ≤ 720/729) :
    (1/4) * ((4 * x) ^ 2 * (2 * (E * G))) +
      (3/2 + 6 * x + 2 * x ^ 2) * E * ((1 + 2 * (4 * x)) * (E * G)) +
      (1 + 2 * x) * E * ((3/2 + 6 * (4 * x) + 2 * (4 * x) ^ 2) * (E * G)) <
      1/4 * (x * (x - 3/2) * E) := by
  have e : (1/4) * ((4 * x) ^ 2 * (2 * (E * G))) +
      (3/2 + 6 * x + 2 * x ^ 2) * E * ((1 + 2 * (4 * x)) * (E * G)) +
      (1 + 2 * x) * E * ((3/2 + 6 * (4 * x) + 2 * (4 * x) ^ 2) * (E * G)) =
      E * (G * (8 * x ^ 2 + E * (80 * x ^ 3 + 130 * x ^ 2 + 45 * x + 3))) := by ring
  rw [e]
  have hQ := hr_Q_bound hx hE0.le hEx
  have hfin := hr_poly_final hx hG0.le hGx
  have h1 : G * (8 * x ^ 2 + E * (80 * x ^ 3 + 130 * x ^ 2 + 45 * x + 3)) ≤
      G * (8 * x ^ 2 + 2 * (80 * x + 145)) :=
    mul_le_mul_of_nonneg_left (by linarith) hG0.le
  have h2 := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 hfin) hE0
  linarith

lemma hr_gb {z E s0 s1 s2 : ℝ} (hz : 0 ≤ z) (n0 : 0 ≤ s0) (n1 : 0 ≤ s1) (n2 : 0 ≤ s2)
    (a0 : s0 ≤ 2 * E) (a1 : s1 ≤ 2 * E) (a2 : s2 ≤ 2 * E) :
    |s0 / 2 - z * s1| ≤ (1 + 2 * z) * E ∧
    |3/4 * s0 - 3 * z * s1 + z ^ 2 * s2| ≤ (3/2 + 6 * z + 2 * z ^ 2) * E ∧
    z ^ 2 * s2 - 3/2 * z * s1 ≤ z ^ 2 * (2 * E) := by
  have h1 := mul_le_mul_of_nonneg_left a1 hz
  have h2 := mul_le_mul_of_nonneg_left a2 (sq_nonneg z)
  have h1' := mul_nonneg hz n1
  have h2' := mul_nonneg (sq_nonneg z) n2
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    by linarith⟩

lemma hr_key_small {x : ℝ} (hx : 13/4 ≤ x) :
    (1/4 + hr_S 0 x / 2 - x * hr_S 1 x) *
      (3/8 + 3/4 * hr_S 0 (4 * x) - 3 * (4 * x) * hr_S 1 (4 * x) +
        (4 * x) ^ 2 * hr_S 2 (4 * x)) <
    (3/8 + 3/4 * hr_S 0 x - 3 * x * hr_S 1 x + x ^ 2 * hr_S 2 x) *
      (1/4 + hr_S 0 (4 * x) / 2 - (4 * x) * hr_S 1 (4 * x)) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < 4 * x := by linarith
  have hFEG : Real.exp (-(4 * x)) = Real.exp (-x) * Real.exp (-(3 * x)) := by
    rw [← Real.exp_add]; ring_nf
  obtain ⟨hγx, hβx, -⟩ := hr_gb hx0.le (hr_S_nonneg 0) (hr_S_nonneg 1) (hr_S_nonneg 2)
    (hr_S_le 0 hx0 (by push_cast; linarith)) (hr_S_le 1 hx0 (by push_cast; linarith))
    (hr_S_le 2 hx0 (by push_cast; linarith))
  obtain ⟨hγy, hβy, hyh⟩ := hr_gb hy0.le (hr_S_nonneg 0) (hr_S_nonneg 1) (hr_S_nonneg 2)
    (hr_S_le 0 hy0 (by push_cast; linarith)) (hr_S_le 1 hy0 (by push_cast; linarith))
    (hr_S_le 2 hy0 (by push_cast; linarith))
  rw [hFEG] at hγy hβy hyh
  have c1 := (hr_prod_bound hβx hγy).1
  have c2 := (hr_prod_bound hγx hβy).2
  have hh := hr_h_ge (x := x) (by linarith)
  have key := hr_key_num hx (Real.exp_pos _) (Real.exp_pos _) (hr_exp_x2 hx0.le)
    (hr_exp_x6 hx0.le)
  rw [← sub_pos]
  have eD : (3/8 + 3/4 * hr_S 0 x - 3 * x * hr_S 1 x + x ^ 2 * hr_S 2 x) *
      (1/4 + hr_S 0 (4 * x) / 2 - (4 * x) * hr_S 1 (4 * x)) -
      (1/4 + hr_S 0 x / 2 - x * hr_S 1 x) *
      (3/8 + 3/4 * hr_S 0 (4 * x) - 3 * (4 * x) * hr_S 1 (4 * x) +
        (4 * x) ^ 2 * hr_S 2 (4 * x)) =
      1/4 * ((x ^ 2 * hr_S 2 x - 3/2 * x * hr_S 1 x) -
        ((4 * x) ^ 2 * hr_S 2 (4 * x) - 3/2 * (4 * x) * hr_S 1 (4 * x))) +
      (3/4 * hr_S 0 x - 3 * x * hr_S 1 x + x ^ 2 * hr_S 2 x) *
        (hr_S 0 (4 * x) / 2 - (4 * x) * hr_S 1 (4 * x)) -
      (hr_S 0 x / 2 - x * hr_S 1 x) *
        (3/4 * hr_S 0 (4 * x) - 3 * (4 * x) * hr_S 1 (4 * x) + (4 * x) ^ 2 * hr_S 2 (4 * x)) := by
    ring
  rw [eD]
  linarith

lemma hr_K_small {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 3/4) :
    hr_S 1 (4 * t) * hr_S 2 t < 4 * hr_S 2 (4 * t) * hr_S 1 t := by
  have h4 : 0 < 4 * t := by linarith
  have eA4 := hr_S1_eq h4
  have eA1 := hr_S1_eq ht0
  have eB4 := hr_S2_eq h4
  have eB1 := hr_S2_eq ht0
  unfold hr_Fd at eA4 eA1
  unfold hr_Fdd at eB4 eB1
  have hx4 : π ^ 2 * t⁻¹ = 4 * (π ^ 2 * (4 * t)⁻¹) := by field_simp
  rw [hx4] at eA1 eB1
  have hx : 13/4 ≤ π ^ 2 * (4 * t)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h4]
    nlinarith [Real.pi_gt_d2]
  have key := hr_key_small hx
  generalize π ^ 2 * (4 * t)⁻¹ = x at eA4 eA1 eB4 eB1 key
  rw [eA4, eA1, eB4, eB1]
  have hu : t⁻¹ = 4 * (4 * t)⁻¹ := by field_simp
  have ht2 : (t ^ 2)⁻¹ = 16 * ((4 * t)⁻¹) ^ 2 := by field_simp; ring
  have h4t2 : ((4 * t) ^ 2)⁻¹ = ((4 * t)⁻¹) ^ 2 := by rw [inv_pow]
  rw [hu, ht2, h4t2]
  have hu0 : 0 < (4 * t)⁻¹ := by positivity
  have hp : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hq4 : 0 < (√(4 * t))⁻¹ := by positivity
  have hq1 : 0 < (√t)⁻¹ := by positivity
  generalize (4 * t)⁻¹ = u at hu0 ⊢
  generalize √π = p at hp ⊢
  generalize (√(4 * t))⁻¹ = q4 at hq4 ⊢
  generalize (√t)⁻¹ = q1 at hq1 ⊢
  have hK : 0 < 16 * p ^ 2 * q4 * q1 * u ^ 3 := by positivity
  have h := mul_lt_mul_of_pos_left key hK
  refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq h ?_) <;> ring

lemma hr_K {t : ℝ} (ht0 : 0 < t) :
    hr_S 1 (4 * t) * hr_S 2 t < 4 * hr_S 2 (4 * t) * hr_S 1 t := by
  rcases le_or_gt t (3/4) with h | h
  · exact hr_K_small ht0 h
  · exact hr_K_large h.le

lemma hr_nat_conv {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, (n:ℝ) ^ 2 * Real.exp (-(n:ℝ) ^ 2 * c) = hr_S 1 c := by
  have hsum : Summable (fun n : ℕ => (n:ℝ) ^ 2 * Real.exp (-(n:ℝ) ^ 2 * c)) := by
    rw [← summable_nat_add_iff 1]
    refine (hr_summ 2 hc).congr (fun m => ?_)
    push_cast
    ring_nf
  rw [hsum.tsum_eq_zero_add]
  unfold hr_S
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_add, Nat.cast_add, Nat.cast_one, mul_one]

lemma hr_R_eq {t : ℝ} (ht : 0 < t) : R t = hr_S 1 (4 * t) / hr_S 1 t := by
  unfold R
  have e : (∑' n : ℕ, (n : ℝ) ^ 2 * Real.exp (-4 * (n : ℝ) ^ 2 * t)) =
      ∑' n : ℕ, (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) ^ 2 * (4 * t)) :=
    tsum_congr (fun n => by ring_nf)
  rw [e, hr_nat_conv (by linarith), hr_nat_conv ht]

/-- The derivative of R is negative on (0, ∞): Jacobi inversion for t ≤ 3/4,
geometric tail bounds for t ≥ 3/4. -/
lemma deriv_neg : ∀ t ∈ Set.Ioi (0 : ℝ), ∃ d : ℝ, HasDerivAt R d t ∧ d < 0 := by
  intro t ht
  have ht0 : 0 < t := ht
  have h4t : 0 < 4 * t := by linarith
  have hA := hr_hasDerivAt_S 1 ht0
  have h4 := (hr_hasDerivAt_S 1 h4t).comp t ((hasDerivAt_id' t).const_mul 4)
  have hpos : 0 < hr_S 1 t := lt_of_lt_of_le (Real.exp_pos _) (hr_S_ge 1 ht0)
  have hq := h4.div hA hpos.ne'
  refine ⟨_, hq.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [Ioi_mem_nhds ht0] with y hy
    exact hr_R_eq hy
  · apply div_neg_of_neg_of_pos _ (by positivity)
    have := hr_K ht0
    simp only [Function.comp_apply, Nat.reduceAdd, mul_one]
    linarith

end OMA.P_mo_511779

open OMA.P_mo_511779 in
theorem OMA.solution : type_of% @OMA.S_mo_511779.main := by
  have hcont : ContinuousOn OMA.S_mo_511779.R (Set.Ioi 0) := fun t ht =>
    (deriv_neg t ht).choose_spec.1.continuousAt.continuousWithinAt
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0) hcont
    (f' := fun t => if h : t ∈ Set.Ioi (0 : ℝ) then (deriv_neg t h).choose else 0) ?_ ?_
  · intro t ht
    rw [interior_Ioi] at ht
    rw [dif_pos ht]
    exact (deriv_neg t ht).choose_spec.1.hasDerivWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [dif_pos ht]
    exact (deriv_neg t ht).choose_spec.2
