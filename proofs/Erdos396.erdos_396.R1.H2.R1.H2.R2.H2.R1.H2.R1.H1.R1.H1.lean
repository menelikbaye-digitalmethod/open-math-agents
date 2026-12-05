import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-! A polynomial minorant for the reciprocal mass of primes. The analytic input is
Mathlib’s pole subtraction for the von Mangoldt function in a residue class. -/

open Filter Topology Finset
open ArithmeticFunction.vonMangoldt
open scoped BigOperators

namespace Arc396Moments

variable {q : ℕ} [NeZero q] {a : ZMod q}

/-- The real-variable form of Mathlib's pole subtraction identity. -/
private theorem real_series_eq (ha : IsUnit a) {y : ℝ} (hy : 1 < y) :
    ∑' n : ℕ, residueClass a n / (n : ℝ) ^ y =
      (LFunctionResidueClassAux a y).re + (q.totient : ℝ)⁻¹ / (y - 1) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _),
    Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_sub,
    Complex.ofReal_one]
  simp_rw [← LFunctionResidueClassAux_real ha hy,
    eqOn_LFunctionResidueClassAux ha (Set.mem_ofPred.mpr (Complex.ofReal_re y ▸ hy)),
    sub_add_cancel, LSeries, LSeries.term]
  refine tsum_congr fun n => ?_
  split_ifs with hn
  · simp [hn, residueClass_apply_zero]
  · rfl

private theorem pole_limit (ha : IsUnit a) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun x : ℝ => x * ∑' n : ℕ, residueClass a n / (n : ℝ) ^ (1+x*d))
      (𝓝[>] 0) (𝓝 ((q.totient : ℝ)⁻¹ / d)) := by
  let f : ℝ → ℂ := fun x => ((1 + max x 0 * d : ℝ) : ℂ)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have haux : Continuous (fun x => (LFunctionResidueClassAux a (f x)).re) := by
    apply Complex.continuous_re.comp
    apply ContinuousOn.comp_continuous (continuousOn_LFunctionResidueClassAux a) hf
    intro x
    change 1 ≤ (1 + max x 0 * d : ℝ)
    linarith [mul_nonneg (le_max_right x 0) hd.le]
  have hlim := ((tendsto_id (x := 𝓝[>] (0:ℝ))).mono_right nhdsWithin_le_nhds).mul
    (haux.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim' := hlim.add_const ((q.totient : ℝ)⁻¹ / d)
  simp only [zero_mul, zero_add] at hlim'
  apply hlim'.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [real_series_eq ha (by linarith [mul_pos hx' hd])]
  dsimp [f]
  rw [max_eq_left hx'.le]
  field_simp
  ring

omit [NeZero q] in
private theorem monomial_term (n k : ℕ) (x : ℝ) :
    residueClass a n / (n : ℝ) * ((n : ℝ) ^ (-x)) ^ (k+1) =
      residueClass a n / (n : ℝ) ^ (1+x*((k:ℝ)+1)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [residueClass_apply_zero]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_mul_natCast hn'.le, Nat.cast_add_one, neg_mul, Real.rpow_neg hn'.le,
    Real.rpow_add hn', Real.rpow_one]
  ring

omit [NeZero q] in
private theorem weighted_monomial_summable (a : ZMod q) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Summable fun n : ℕ => residueClass a n / (n : ℝ) ^ (1+x*((k:ℝ)+1)) :=
  LSeries.summable_real_of_abscissaOfAbsConv_lt
    ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by
      exact_mod_cast (show 1 < 1+x*((k:ℝ)+1) by linarith [mul_pos hx (show 0 < (k:ℝ)+1 by positivity)])))

omit [NeZero q] in
private theorem expand_term (s : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    residueClass a n / (n : ℝ) * (∑ k ∈ s, c k * ((n : ℝ) ^ (-x)) ^ (k+1)) =
      ∑ k ∈ s, c k * (residueClass a n / (n : ℝ) ^ (1+x*((k:ℝ)+1))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← monomial_term]
  ring

omit [NeZero q] in
theorem weighted_polynomial_summable (a : ZMod q) (s : Finset ℕ) (c : ℕ → ℝ)
    {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ =>
      residueClass a n / (n : ℝ) * (∑ k ∈ s, c k * ((n : ℝ) ^ (-x)) ^ (k+1)) := by
  simp_rw [expand_term]
  exact summable_sum fun k _ => (weighted_monomial_summable a hx k).mul_left (c k)

theorem weighted_polynomial_tendsto (ha : IsUnit a) (s : Finset ℕ) (c : ℕ → ℝ) :
    Tendsto (fun x : ℝ => x * ∑' n : ℕ, residueClass a n / (n : ℝ) *
      (∑ k ∈ s, c k * ((n : ℝ) ^ (-x)) ^ (k+1)))
      (𝓝[>] 0) (𝓝 ((q.totient : ℝ)⁻¹ * ∑ k ∈ s, c k / ((k:ℝ)+1))) := by
  have hlim := tendsto_finsetSum s (fun k _ =>
    (pole_limit ha (d := (k:ℝ)+1) (by positivity)).const_mul (c k))
  have he : (∑ k ∈ s, c k * ((q.totient : ℝ)⁻¹ / ((k:ℝ)+1))) =
      (q.totient : ℝ)⁻¹ * ∑ k ∈ s, c k / ((k:ℝ)+1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [← he]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  simp_rw [expand_term]
  rw [Summable.tsum_finsetSum (fun k (_ : k ∈ s) =>
    (weighted_monomial_summable a hx' k).mul_left (c k)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [tsum_mul_left]
  ring

omit [NeZero q] in
theorem weighted_primes_summable (a : ZMod q) (s : Finset ℕ) (c : ℕ → ℝ)
    {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ => (if n.Prime then residueClass a n else 0) / (n : ℝ) *
      (∑ k ∈ s, c k * ((n : ℝ) ^ (-x)) ^ (k+1)) := by
  have h := (weighted_polynomial_summable a s c hx).indicator {n : ℕ | n.Prime}
  apply h.congr
  intro n
  by_cases hp : n.Prime <;> simp [Set.indicator, hp]

theorem weighted_primes_tendsto (ha : IsUnit a) (s : Finset ℕ) (c : ℕ → ℝ) :
    Tendsto (fun x : ℝ => x * ∑' n : ℕ, (if n.Prime then residueClass a n else 0) / (n : ℝ) *
      (∑ k ∈ s, c k * ((n : ℝ) ^ (-x)) ^ (k+1)))
      (𝓝[>] 0) (𝓝 ((q.totient : ℝ)⁻¹ * ∑ k ∈ s, c k / ((k:ℝ)+1))) := by
  let w (x : ℝ) (n : ℕ) : ℝ := ∑ k ∈ s, c k * ((n : ℝ) ^ (-x)) ^ (k+1)
  let h (n : ℕ) : ℝ := (if n.Prime then 0 else residueClass a n) / (n : ℝ)
  let A : ℝ := ∑ k ∈ s, |c k|
  have hh : Summable h := summable_residueClass_non_primes_div a
  have hn0 (n : ℕ) : 0 ≤ h n := by
    dsimp [h]
    split_ifs <;> positivity [residueClass_nonneg a n]
  have hw {x : ℝ} (hx : 0 < x) (n : ℕ) : ‖h n * w x n‖ ≤ h n * A := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [h]
    have hbase : (n : ℝ) ^ (-x) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn0 n)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (hn0 n)
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ)^(-x))^(k+1))]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by positivity) hbase)
  have hh' {x : ℝ} (hx : 0 < x) : Summable (fun n => ‖h n * w x n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hw hx) (hh.mul_right A)
  have zeroLimit : Tendsto (fun x : ℝ => x * ∑' n, h n * w x n) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (g := fun x : ℝ => x * ∑' n, h n * A) (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : 0 < x := hx
      rw [norm_mul, Real.norm_of_nonneg hx'.le]
      exact mul_le_mul_of_nonneg_left
        ((norm_tsum_le_tsum_norm (hh' hx')).trans <| (hh' hx').tsum_le_tsum (hw hx') (hh.mul_right A)) hx'.le
    · simpa using ((tendsto_id (x := 𝓝[>] (0:ℝ))).mono_right nhdsWithin_le_nhds).mul_const
        (∑' n, h n * A)
  have hl := (weighted_polynomial_tendsto ha s c).sub zeroLimit
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have hsplit : (∑' n : ℕ, residueClass a n / n * w x n) =
      (∑' n : ℕ, (if n.Prime then residueClass a n else 0) / n * w x n) + ∑' n, h n * w x n := by
    rw [← (weighted_primes_summable a s c hx').tsum_add (summable_norm_iff.mp (hh' hx'))]
    apply tsum_congr
    intro n
    by_cases hp : n.Prime <;> simp [hp, h, w]
  change x * (∑' n : ℕ, residueClass a n / n * w x n) - _ = _
  rw [hsplit, mul_add]
  ring

end Arc396Moments

open Finset Filter Real
open scoped Topology BigOperators
namespace PrimeWindow

/-- Coefficients of the polynomial weight, starting with the linear coefficient. -/
def coeff : ℕ → ℝ
  | 0 => -847
  | 1 => 682704
  | 2 => -185203136
  | 3 => 20398190976
  | 4 => -1168435725504
  | 5 => 39781682327552
  | 6 => -879330697260032
  | 7 => 13433611250663424
  | 8 => -148608338280644608
  | 9 => 1233384781230899200
  | 10 => -7891164568416419840
  | 11 => 39735225400965464064
  | 12 => -159965557585067638784
  | 13 => 520907180848751575040
  | 14 => -1383496750475979522048
  | 15 => 3013016627809724923904
  | 16 => -5394752447180181602304
  | 17 => 7940811636738659188736
  | 18 => -9581246995220958019584
  | 19 => 9418095836542414094336
  | 20 => -7465189834272540721152
  | 21 => 4697021363260850438144
  | 22 => -2290698560353079394304
  | 23 => 834543152940214910976
  | 24 => -213683417419754766336
  | 25 => 34290407562798956544
  | 26 => -2594073385365405696
  | _ => 0

/-- A polynomial whose square concentrates the weight between 1/8 and 7/32. -/
def shape (y : ℝ) : ℝ :=
  -100663296 * y ^ 12 + 648019968 * y ^ 11 - 1836056576 * y ^ 10 + 3006791680 * y ^ 9 - 3140911104 * y ^ 8 + 2177261568 * y ^ 7 - 1008502784 * y ^ 6 + 305894912 * y ^ 5 - 57590784 * y ^ 4 + 6033952 * y ^ 3 - 281896 * y ^ 2 + 4364 * y - 11

def weight (y : ℝ) : ℝ := y * (8*y-1) * (7-32*y) * (shape y)^2

theorem weight_eq (y : ℝ) : weight y = ∑ k ∈ range 27, coeff k * y^(k+1) := by
  norm_num [Finset.sum_range_succ, coeff, shape, weight]
  ring

/-- The integral of weight(y)/y over the unit interval equals 16352210551/16900975. -/
theorem moment_pos : 0 < ∑ k ∈ range 27, coeff k / ((k:ℝ)+1) := by
  norm_num [Finset.sum_range_succ, coeff]

theorem weight_nonpos {y : ℝ} (hy : 0 ≤ y) (hout : y ≤ 1/8 ∨ 7/32 ≤ y) :
    weight y ≤ 0 := by
  unfold weight
  apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  rcases hout with h | h
  · apply mul_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonneg_of_nonpos hy (by linarith)
    · linarith
  · apply mul_nonpos_of_nonneg_of_nonpos
    · exact mul_nonneg hy (by linarith)
    · linarith

def weightBound : ℝ := ∑ k ∈ range 27, |coeff k|

theorem weight_le {y : ℝ} (hy : 0 ≤ y) (h1 : y ≤ 1) : weight y ≤ weightBound := by
  rw [weight_eq]
  apply Finset.sum_le_sum
  intro k _
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hy _)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy h1))

noncomputable def scale (t : ℕ) : ℝ := Real.log 2 / Real.log t

theorem scale_pos {t : ℕ} (ht : 1 < t) : 0 < scale t :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by exact_mod_cast ht))

theorem scale_limit : Tendsto scale atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨Tendsto.div_atTop (a := Real.log 2) tendsto_const_nhds
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop), ?_⟩
  filter_upwards [eventually_gt_atTop 1] with t ht using scale_pos ht

theorem at_scale {t : ℕ} (ht : 1 < t) : (t : ℝ) ^ (-scale t) = 1/2 := by
  have h : (1:ℝ) < t := by exact_mod_cast ht
  rw [Real.rpow_neg (by positivity), Real.rpow_def_of_pos (by linarith)]
  have he : Real.log t * scale t = Real.log 2 := by
    unfold scale
    field_simp [(Real.log_pos h).ne']
  rw [he, Real.exp_log (by norm_num : (0:ℝ)<2)]
  norm_num

theorem two_at_scale : ∀ᶠ t : ℕ in atTop, (7/8 : ℝ) ≤ 2 ^ (-scale t) := by
  have h₀ := (Real.continuousAt_const_rpow (a:=(2:ℝ)) (b:=0) (by norm_num)).tendsto.comp
    (by simpa using (scale_limit.mono_right nhdsWithin_le_nhds).neg)
  have h : Tendsto (fun t => (2:ℝ)^(-scale t)) atTop (𝓝 1) := by simpa [Function.comp_def] using h₀
  exact h.eventually_const_le (by norm_num)

theorem outside_nonpos {t n : ℕ} (ht : 1 < t) (hn : 0 < n)
    (h2 : (7/8:ℝ) ≤ 2 ^ (-scale t)) (hout : n ∉ Ioc (2*t^2) (t^3)) :
    weight ((n:ℝ)^(-scale t)) ≤ 0 := by
  have hpos : (0:ℝ)<n := by exact_mod_cast hn
  apply weight_nonpos (Real.rpow_nonneg hpos.le _)
  have power (k : ℕ) : ((t:ℝ)^k)^(-scale t) = (1/2:ℝ)^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.rpow_natCast, at_scale ht]
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at hout
  rcases hout with h | h
  · right
    have hle : (n:ℝ) ≤ 2*(t:ℝ)^2 := by exact_mod_cast h
    have hpow := Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.mpr (scale_pos ht).le)
    rw [Real.mul_rpow (by norm_num) (by positivity), power] at hpow
    nlinarith
  · left
    have hle : (t:ℝ)^3 ≤ n := by exact_mod_cast h.le
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr (scale_pos ht).le)
    rw [power] at hpow
    norm_num at hpow ⊢
    exact hpow

theorem log_window {t n : ℕ} (ht : 1 < t) (hn : 0 < n) (h : n ≤ t^3) :
    scale t * Real.log n ≤ 3 * Real.log 2 := by
  have ln := Real.log_le_log (by exact_mod_cast hn : (0:ℝ)<n) (by exact_mod_cast h : (n:ℝ) ≤ (t:ℝ)^3)
  rw [Real.log_pow] at ln
  have hm := mul_le_mul_of_nonneg_left ln (scale_pos ht).le
  have hcancel : scale t * Real.log t = Real.log 2 :=
    div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast ht : (1:ℝ)<t)).ne'
  norm_num at hm
  nlinarith only [hm, hcancel]

open ArithmeticFunction ArithmeticFunction.vonMangoldt

def window {q : ℕ} (t : ℕ) (a : ZMod q) : Finset ℕ :=
  (Ioc (2*t^2) (t^3)).filter (fun n => n.Prime ∧ (n:ZMod q) = a)

noncomputable def boundConstant : ℝ := 3 * Real.log 2 * weightBound

theorem boundConstant_nonneg : 0 ≤ boundConstant := by
  have hb : 0 ≤ weightBound := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  unfold boundConstant
  positivity

private theorem term_le {q : ℕ} (a : ZMod q) {t : ℕ} (ht : 1 < t)
    (h2 : (7/8:ℝ) ≤ 2 ^ (-scale t)) (n : ℕ) :
    scale t * ((if n.Prime then residueClass a n else 0) / (n:ℝ) * weight ((n:ℝ)^(-scale t))) ≤
    (if n ∈ window t a then boundConstant * (n:ℝ)⁻¹ else 0) := by
  classical
  by_cases hp : n.Prime
  · simp only [hp, if_true]
    have hn : 0 < (n:ℝ) := by exact_mod_cast hp.pos
    by_cases ha : (n : ZMod q) = a
    · have hr : residueClass a n = Real.log n := by
        simp [residueClass, ha, vonMangoldt_apply_prime hp]
      rw [hr]
      by_cases hi : n ∈ Ioc (2*t^2) (t^3)
      · have hw : n ∈ window t a := mem_filter.mpr ⟨hi,hp,ha⟩
        rw [if_pos hw]
        have hl := log_window ht hp.pos (mem_Ioc.mp hi).2
        have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hp.one_le)
        have hy : 0 ≤ (n:ℝ)^(-scale t) := Real.rpow_nonneg hn.le _
        have hy1 : (n:ℝ)^(-scale t) ≤ 1 := by
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le) (neg_nonpos.mpr (scale_pos ht).le)
        have hb : 0 ≤ weightBound := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hmul := mul_le_mul (weight_le hy hy1) hl (mul_nonneg (scale_pos ht).le hln) hb
        calc
          _ = (weight ((n:ℝ)^(-scale t)) * (scale t * Real.log n)) * (n:ℝ)⁻¹ := by ring
          _ ≤ _ := by
            simpa [boundConstant, mul_comm weightBound] using mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hn.le)
      · have hw : n ∉ window t a := fun h => hi (mem_filter.mp h).1
        rw [if_neg hw]
        exact mul_nonpos_of_nonneg_of_nonpos (scale_pos ht).le
          (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) hn.le)
            (outside_nonpos ht hp.pos h2 hi))
    · have hr : residueClass a n = 0 := by simp [residueClass, ha]
      have hw : n ∉ window t a := fun h => ha (mem_filter.mp h).2.2
      simp [hr, hw]
  · have hw : n ∉ window t a := fun h => hp (mem_filter.mp h).2.1
    simp [hp,hw]

theorem window_comparison {q : ℕ} (a : ZMod q) {t : ℕ} (ht : 1 < t)
    (h2 : (7/8:ℝ) ≤ 2 ^ (-scale t))
    (hs : Summable (fun n : ℕ => (if n.Prime then residueClass a n else 0) / (n:ℝ) * weight ((n:ℝ)^(-scale t)))) :
    scale t * ∑' n : ℕ, (if n.Prime then residueClass a n else 0) / (n:ℝ) * weight ((n:ℝ)^(-scale t)) ≤
      boundConstant * ∑ n ∈ window t a, (n:ℝ)⁻¹ := by
  classical
  let g (n : ℕ) := if n ∈ window t a then boundConstant * (n:ℝ)⁻¹ else 0
  have hg (n : ℕ) (hn : n ∉ window t a) : g n = 0 := by simp [g, hn]
  have hf : Summable g := summable_of_ne_finset_zero hg
  rw [← tsum_mul_left]
  refine ((hs.mul_left (scale t)).tsum_le_tsum (fun n => term_le a ht h2 n) hf).trans_eq ?_
  rw [tsum_eq_sum hg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn => by simp [g,hn]

noncomputable def mass (q : ℕ) : ℝ := (q.totient:ℝ)⁻¹ * ∑ k ∈ range 27, coeff k / ((k:ℝ)+1)

theorem mass_pos {q : ℕ} [NeZero q] : 0 < mass q :=
  mul_pos (inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero)) moment_pos

theorem eventual_mass {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∀ᶠ t : ℕ in atTop, mass q / 2 ≤ boundConstant * ∑ p ∈ window t a, (p:ℝ)⁻¹ := by
  have hh := (Arc396Moments.weighted_primes_tendsto ha (range 27) coeff).comp scale_limit
  have low := hh.eventually_const_le (show mass q / 2 < mass q from half_lt_self mass_pos)
  filter_upwards [low, two_at_scale, eventually_gt_atTop 1] with t h h2 ht
  apply le_trans _ (window_comparison a ht h2 ?_)
  · simpa only [Function.comp_apply, weight_eq] using h
  · simpa only [weight_eq] using Arc396Moments.weighted_primes_summable a (range 27) coeff (scale_pos ht)

theorem uniform_prime_window : ∃ A T : ℕ, ∀ t ≥ T, ∀ a : ℕ, 1 ≤ a → a ≤ 36 →
    (1:ℚ) ≤ A * ∑ p ∈ (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p % 37 = a), (p:ℚ)⁻¹ := by
  classical
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have mpos := half_pos (mass_pos (q:=37))
  obtain ⟨A,hA⟩ := exists_nat_ge (boundConstant / (mass 37 / 2))
  have hA' := (div_le_iff₀ mpos).mp hA
  have hu : ∀ᶠ t : ℕ in atTop, ∀ u : (ZMod 37)ˣ, mass 37 / 2 ≤
      boundConstant * ∑ p ∈ window t (u:ZMod 37), (p:ℝ)⁻¹ :=
    eventually_all.mpr fun u => eventual_mass u.isUnit
  obtain ⟨T,hT⟩ := eventually_atTop.1 hu
  refine ⟨A,T,?_⟩
  intro t ht a ha ha'
  have ha37 : a < 37 := by omega
  have hav : (a:ZMod 37).val = a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha37]
  have hunit : IsUnit (a:ZMod 37) := by
    apply isUnit_iff_ne_zero.mpr
    intro he
    rw [he, ZMod.val_zero] at hav
    omega
  obtain ⟨u,hu⟩ := hunit
  have lo := hT t ht u
  rw [hu] at lo
  have hw : window t (a:ZMod 37) =
      (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p % 37 = a) := by
    ext p
    simp only [window, mem_filter, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt ha37]
  rw [hw] at lo
  have hs : 0 ≤ ∑ p ∈ (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p % 37 = a), (p:ℝ)⁻¹ :=
    sum_nonneg fun _ _ => by positivity
  have hlarge := lo.trans (mul_le_mul_of_nonneg_right hA' hs)
  have hreal : (1:ℝ) ≤ A * ∑ p ∈ (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p % 37 = a), (p:ℝ)⁻¹ := by
    apply (mul_le_mul_iff_right₀ mpos).mp
    linarith only [hlarge]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact hreal

end PrimeWindow

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := PrimeWindow.uniform_prime_window
