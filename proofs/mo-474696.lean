import OMAStatements.S_mo_474696
import Mathlib

namespace MO474696
open OMA.S_mo_474696
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators ProbabilityTheory

private def scale (a t : ℝ) : ℝ := 1 + 2*a*t

private theorem scale_pos {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : 0 < scale a t := by
  unfold scale
  positivity

private theorem sqrt_factor_antitone {a s t : ℝ} (ha : 0 ≤ a)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (Real.sqrt (scale a t))⁻¹ ≤ (Real.sqrt (scale a s))⁻¹ := by
  apply inv_anti₀ (Real.sqrt_pos.2 (scale_pos ha hs))
  apply Real.sqrt_le_sqrt
  unfold scale
  gcongr

private theorem kernel_nonneg {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    0 ≤ kernel p i t := by
  unfold kernel
  by_cases h : 0 ≤ 1 + 2*p i*t
  · positivity
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h), inv_zero,
      zero_mul, mul_zero]

private theorem kernel_mono {n : ℕ} {p : Fin n → ℝ} {i : Fin n}
    (hp : ∀ j, 0 ≤ p j) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    kernel p i t ≤ kernel p i s := by
  unfold kernel
  have h₁ : (1 + 2*p i*t)⁻¹ ≤ (1 + 2*p i*s)⁻¹ := by
    apply inv_anti₀ (scale_pos (hp i) hs)
    change 1 + 2*p i*s ≤ 1 + 2*p i*t
    gcongr
    exact mul_nonneg (by norm_num) (hp i)
  apply mul_le_mul h₁ _ _ (inv_nonneg.mpr (scale_pos (hp i) hs).le)
  · apply Finset.prod_le_prod
    · intro j _
      positivity
    · intro j _
      exact sqrt_factor_antitone (hp j) hs hst
  · positivity

private theorem kernel_continuous {n : ℕ} {p : Fin n → ℝ} {i : Fin n}
    (hp : ∀ j, 0 ≤ p j) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousAt (kernel p i) t := by
  unfold kernel
  apply ContinuousAt.mul
  · apply ContinuousAt.inv₀ (by fun_prop)
    exact (scale_pos (hp i) ht).ne'
  · apply tendsto_finsetProd Finset.univ
    intro j _
    apply ContinuousAt.inv₀ (by fun_prop)
    exact (Real.sqrt_pos.2 (scale_pos (hp j) ht)).ne'

private theorem initial_bound {n : ℕ} {p : Fin n → ℝ} {i : Fin n}
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) :
    1 ≤ Real.exp 3 * kernel p i 1 := by
  have hpi : p i ≤ 1 := hsum ▸ Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  have hj (j : Fin n) : Real.sqrt (scale (p j) 1) ≤ Real.exp (p j) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← Real.exp_nat_mul]
    norm_num [scale]
    exact Real.add_one_le_exp (2 * p j) |> (by simpa [add_comm] using ·)
  have hmain : scale (p i) 1 * ∏ j, Real.sqrt (scale (p j) 1) ≤ Real.exp 3 := calc
    _ ≤ Real.exp (2*p i) * ∏ j, Real.exp (p j) := by
      have he : scale (p i) 1 ≤ Real.exp (2*p i) := by
        simpa [scale, add_comm] using Real.add_one_le_exp (2*p i)
      exact mul_le_mul he (Finset.prod_le_prod (by intros; positivity) (fun j _ => hj j))
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Real.exp_add, hsum]
      exact Real.exp_le_exp.mpr (by linarith)
  have hd : 0 < scale (p i) 1 * ∏ j, Real.sqrt (scale (p j) 1) := by
    exact mul_pos (scale_pos (hp i) zero_le_one)
      (Finset.prod_pos (fun j _ => Real.sqrt_pos.2 (scale_pos (hp j) zero_le_one)))
  calc
    1 = (scale (p i) 1 * ∏ j, Real.sqrt (scale (p j) 1)) *
      (scale (p i) 1 * ∏ j, Real.sqrt (scale (p j) 1))⁻¹ := (mul_inv_cancel₀ hd.ne').symm
    _ ≤ Real.exp 3 * (scale (p i) 1 * ∏ j, Real.sqrt (scale (p j) 1))⁻¹ :=
      mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = _ := by simp [kernel, scale, mul_comm, Finset.prod_inv_distrib]

private theorem kernel_split {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (t : ℝ)
    (h : 0 < scale (p i) t) :
    kernel p i t = (scale (p i) t)^(-(3/2 : ℝ)) *
      ∏ j ∈ Finset.univ.erase i, (Real.sqrt (scale (p j) t))⁻¹ := by
  change (scale (p i) t)⁻¹ * (∏ j, (Real.sqrt (scale (p j) t))⁻¹) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, Real.sqrt_eq_rpow,
    ← Real.rpow_neg h.le, ← Real.rpow_neg_one (scale (p i) t), ← Real.rpow_add h]
  norm_num

private theorem kernel_tail_pointwise {n : ℕ} {p : Fin n → ℝ} {i : Fin n}
    (hp : ∀ j, 0 ≤ p j) {T t : ℝ} (hT : 0 < T)
    (hcut : 1 ≤ p i*T) (ht : T ≤ t) :
    kernel p i t ≤ (3 * kernel p i T * T^(3/2 : ℝ)) * t^(-(3/2 : ℝ)) := by
  have ht₀ := hT.trans_le ht
  have hr : 0 < t/(2*T) := by positivity
  have hscale : scale (p i) T * (t/(2*T)) ≤ scale (p i) t := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2*T)]
    unfold scale
    nlinarith [mul_nonneg (show 0 ≤ p i*T - 1 by linarith) ht₀.le]
  have hTpos := scale_pos (hp i) hT.le
  have htpos := scale_pos (hp i) ht₀.le
  have hs : (scale (p i) t)^(-(3/2 : ℝ)) ≤
      (scale (p i) T)^(-(3/2 : ℝ)) * (t/(2*T))^(-(3/2 : ℝ)) := by
    rw [← Real.mul_rpow hTpos.le hr.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hTpos hr) hscale (by norm_num)
  have hconstant : (2 : ℝ)^(3/2 : ℝ) ≤ 3 := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have h : Real.sqrt 2 ≤ 3/2 := (Real.sqrt_le_iff).2 (by norm_num)
    linarith
  have hquot : (t/(2*T))^(-(3/2 : ℝ)) ≤ 3 * T^(3/2 : ℝ) * t^(-(3/2 : ℝ)) := by
    rw [Real.div_rpow ht₀.le (by positivity), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hT.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg hT.le]
    rw [div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
    grw [hconstant]
    simp [mul_comm, mul_assoc]
  have hprod :
      (∏ j ∈ Finset.univ.erase i, (Real.sqrt (scale (p j) t))⁻¹) ≤
      ∏ j ∈ Finset.univ.erase i, (Real.sqrt (scale (p j) T))⁻¹ := by
    apply Finset.prod_le_prod
    · intros; positivity
    · intro j _
      exact sqrt_factor_antitone (hp j) hT.le ht
  let R := ∏ j ∈ Finset.univ.erase i, (Real.sqrt (scale (p j) T))⁻¹
  have hR : 0 ≤ R := Finset.prod_nonneg fun j _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hmain := mul_le_mul hs hprod
    (Finset.prod_nonneg (fun j _ => inv_nonneg.mpr (Real.sqrt_nonneg _)))
    (mul_nonneg (Real.rpow_nonneg hTpos.le _) (Real.rpow_nonneg hr.le _))
  rw [kernel_split p i t htpos, kernel_split p i T hTpos]
  calc
    _ ≤ ((scale (p i) T)^(-(3/2 : ℝ)) * (t/(2*T))^(-(3/2 : ℝ))) * R := hmain
    _ ≤ ((scale (p i) T)^(-(3/2 : ℝ)) * (3 * T^(3/2 : ℝ) * t^(-(3/2 : ℝ)))) * R :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hquot (Real.rpow_nonneg hTpos.le _)) hR
    _ = _ := by dsimp [R]; ring

private theorem kernel_integrable_bound {n : ℕ} {p : Fin n → ℝ} {i : Fin n}
    (hp : ∀ j, 0 ≤ p j) {T : ℝ} (hT : 0 < T) (hcut : 1 ≤ p i*T) :
    IntegrableOn (kernel p i) (Ioi T) ∧
      (∫ t in Ioi T, kernel p i t) ≤ 6*T*kernel p i T := by
  let A := 3 * kernel p i T * T^(3/2 : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity [kernel_nonneg p i T]
  have hmeas : Measurable (kernel p i) := by unfold kernel; fun_prop
  have hdom : IntegrableOn (fun t : ℝ => A * t^(-(3/2 : ℝ))) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul A
  have hb (t : ℝ) (ht : t ∈ Ioi T) : kernel p i t ≤ A * t^(-(3/2 : ℝ)) :=
    kernel_tail_pointwise hp hT hcut ht.le
  have hint : IntegrableOn (kernel p i) (Ioi T) := by
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (kernel_nonneg p i t)]
    exact hb t ht
  refine ⟨hint, (setIntegral_mono_on hint hdom measurableSet_Ioi hb).trans_eq ?_⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT]
  have hem : (-(3/2 : ℝ)) + 1 = -(1/2 : ℝ) := by ring
  rw [hem]
  unfold A
  have he : T^(3/2 : ℝ) * T^(-(1/2 : ℝ)) = T := by
    rw [← Real.rpow_add hT, show (3/2 : ℝ) + -(1/2 : ℝ) = 1 by ring, Real.rpow_one]
  calc
    _ = 6 * kernel p i T * (T^(3/2 : ℝ) * T^(-(1/2 : ℝ))) := by ring
    _ = _ := by rw [he]; ring

private theorem quadrature {n : ℕ} {p : Fin n → ℝ} {i : Fin n}
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (K : ℕ) (hcut : 1 ≤ p i*(2:ℝ)^K) :
    IntegrableOn (kernel p i) (Ioi 0) ∧
      (∑ k ∈ Finset.range (K+1), (2:ℝ)^k * kernel p i ((2:ℝ)^k)) / 2 ≤
        ∫ t in Ioi 0, kernel p i t ∧
      (∫ t in Ioi 0, kernel p i t) ≤ (Real.exp 3 + 7) *
        ∑ k ∈ Finset.range (K+1), (2:ℝ)^k * kernel p i ((2:ℝ)^k) := by
  let g := kernel p i
  let d (k : ℕ) : ℝ := (2:ℝ)^k
  let a (k : ℕ) : ℝ := d k * g (d k)
  let T := d K
  have hd (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  have ha (k : ℕ) : 0 ≤ a k := mul_nonneg (hd k).le (kernel_nonneg p i _)
  have hs (k : ℕ) : d (k+1) = 2*d k := by simp [d, pow_succ, mul_comm]
  have hstep (k : ℕ) : d k ≤ d (k+1) := by rw [hs]; linarith [hd k]
  have hconst (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      IntervalIntegrable g volume s t := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [uIcc_of_le hst] at hx
    exact (kernel_continuous hp x (hs.trans hx.1)).continuousWithinAt
  have rect (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      (t-s)*g t ≤ (∫ x in s..t, g x) ∧ (∫ x in s..t, g x) ≤ (t-s)*g s := by
    constructor
    · simpa using intervalIntegral.integral_mono_on hst intervalIntegrable_const (hconst s t hs hst)
        (fun x hx => kernel_mono hp (hs.trans hx.1) hx.2)
    · simpa using intervalIntegral.integral_mono_on hst (hconst s t hs hst) intervalIntegrable_const
        (fun x hx => kernel_mono hp hs hx.1)
  have first : g 1 ≤ (∫ x in (0:ℝ)..1, g x) ∧ (∫ x in (0:ℝ)..1, g x) ≤ 1 := by
    have h := rect 0 1 le_rfl zero_le_one
    have hg : g 0 = 1 := by simp [g, kernel]
    simpa [hg] using h
  have hb (k : ℕ) : (∑ j ∈ Finset.range (k+1), a j)/2 ≤ (∫ x in (0:ℝ)..d k, g x) ∧
      (∫ x in (0:ℝ)..d k, g x) ≤ 1 + ∑ j ∈ Finset.range k, a j := by
    induction k with
    | zero =>
      have hz : d 0 = 1 := by simp [d]
      rw [hz]
      have h0 : a 0 = g 1 := by simp [a,d]
      simp only [Finset.sum_range_zero, add_zero, Finset.sum_range_succ, h0]
      exact ⟨(by linarith [first.1, kernel_nonneg p i 1]), first.2⟩
    | succ k ih =>
      have hi := intervalIntegral.integral_add_adjacent_intervals
        (hconst 0 (d k) le_rfl (hd k).le) (hconst (d k) (d (k+1)) (hd k).le (hstep k))
      have hn := rect (d k) (d (k+1)) (hd k).le (hstep k)
      have hh : d (k+1) - d k = d k := by rw [hs]; ring
      have hleft : (d (k+1) - d k) * g (d (k+1)) = a (k+1)/2 := by
        rw [hh]
        dsimp [a]
        rw [hs]
        ring
      rw [hleft, hh] at hn
      constructor
      · rw [Finset.sum_range_succ _ (k+1), ← hi]
        linarith [hn.1, ih.1]
      · rw [Finset.sum_range_succ _ k, ← hi]
        have hh' := hn.2
        change _ ≤ a k at hh'
        linarith [hh', ih.2]
  obtain ⟨htail, htailB⟩ := kernel_integrable_bound hp (hd K) hcut
  have hwhole : Ioc 0 T ∪ Ioi T = Ioi 0 := Ioc_union_Ioi_eq_Ioi (hd K).le
  have hhead : IntegrableOn g (Ioc 0 T) := (hconst 0 T le_rfl (hd K).le).1
  have hintegrable : IntegrableOn g (Ioi 0) := by
    rw [← hwhole]
    exact hhead.union htail
  have hsplit :
      (∫ t in Ioi 0, g t) = (∫ t in (0:ℝ)..T, g t) + ∫ t in Ioi T, g t := by
    rw [← hwhole, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hhead htail,
      intervalIntegral.integral_of_le (hd K).le]
  refine ⟨hintegrable, ?_, ?_⟩
  · rw [hsplit]
    exact (hb K).1.trans (le_add_of_nonneg_right (integral_nonneg (kernel_nonneg p i)))
  · rw [hsplit]
    let S := ∑ j ∈ Finset.range (K+1), a j
    change _ ≤ (Real.exp 3 + 7) * S
    have h0 : a 0 ≤ S := by
      exact Finset.single_le_sum (fun j _ => ha j) (Finset.mem_range.mpr (Nat.zero_lt_succ _))
    have hK : a K ≤ S := by
      exact Finset.single_le_sum (fun j _ => ha j) (Finset.mem_range.mpr (Nat.lt_succ_self _))
    have hsumle : (∑ j ∈ Finset.range K, a j) ≤ S := by
      dsimp [S]
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (ha K)
    have hbase : 1 ≤ Real.exp 3 * a 0 := by
      simpa [a,d,g] using initial_bound hp hsum (i := i)
    have hheadB := (hb K).2
    have htailB' : (∫ t in Ioi T, g t) ≤ 6 * a K := by
      simpa only [a, mul_assoc] using htailB
    have her : 1 ≤ Real.exp 3 * S := hbase.trans (mul_le_mul_of_nonneg_left h0 (by positivity))
    linarith

private theorem tilted_gaussians (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (∫ x : ℝ, Real.exp (-a*t*x^2) ∂gaussianReal 0 1) = (Real.sqrt (scale a t))⁻¹ ∧
    (∫ x : ℝ, x^2 * Real.exp (-a*t*x^2) ∂gaussianReal 0 1) =
      (scale a t)⁻¹ * (Real.sqrt (scale a t))⁻¹ := by
  let c := scale a t
  have hc : 0 < c := scale_pos ha ht
  let v : ℝ≥0 := ⟨c⁻¹, (inv_pos.mpr hc).le⟩
  have hv : v ≠ 0 := by
    intro he
    have hh := congrArg (fun z : ℝ≥0 => (z : ℝ)) he
    exact (inv_pos.mpr hc).ne' hh
  have he (x : ℝ) : gaussianPDFReal 0 1 x * Real.exp (-a*t*x^2) =
      (Real.sqrt c)⁻¹ * gaussianPDFReal 0 v x := by
    simp only [gaussianPDFReal_def 0 1, gaussianPDFReal_def 0 v, sub_zero, NNReal.coe_one, mul_one, v]
    change (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-x^2/(2:ℝ)) * Real.exp (-a*t*x^2) =
      (Real.sqrt c)⁻¹ * ((Real.sqrt (2*Real.pi*c⁻¹))⁻¹ * Real.exp (-x^2/(2*c⁻¹)))
    rw [mul_assoc, ← Real.exp_add, Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),
      Real.sqrt_inv, mul_inv, inv_inv]
    have harg : -x^2/(2:ℝ) + -a*t*x^2 = -x^2/(2*c⁻¹) := by
      field_simp [hc.ne']
      dsimp [c, scale]
      ring
    rw [harg]
    have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    field_simp
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simp only [integral_id_gaussianReal, sub_zero] at hvar
  have hplain : (∫ x : ℝ, Real.exp (-a*t*x^2) ∂gaussianReal 0 1) = (Real.sqrt c)⁻¹ := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    simp_rw [smul_eq_mul, he]
    rw [integral_const_mul]
    rw [integral_gaussianPDFReal_eq_one 0 hv, mul_one]
  refine ⟨hplain, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  have hh (x : ℝ) : gaussianPDFReal 0 1 x * (x^2 * Real.exp (-a*t*x^2)) =
      (Real.sqrt c)⁻¹ * (gaussianPDFReal 0 v x * x^2) := by
    rw [show gaussianPDFReal 0 1 x * (x^2 * Real.exp (-a*t*x^2)) =
        (gaussianPDFReal 0 1 x * Real.exp (-a*t*x^2))*x^2 by ring, he]
    ring
  simp_rw [hh]
  rw [integral_const_mul]
  have hvar' : (∫ x : ℝ, gaussianPDFReal 0 v x * x^2) = c⁻¹ := by
    change _ = (v : ℝ)
    rw [← hvar, integral_gaussianReal_eq_integral_smul hv]
    rfl
  rw [hvar']
  exact mul_comm _ _

private noncomputable abbrev law (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

private def total {n : ℕ} (p : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ j, p j * (x j)^2

private noncomputable def bump {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  p i * (x i)^2 * Real.exp (-(total p x)*t)

private theorem total_bounds {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (i : Fin n) (x : Fin n → ℝ) : 0 ≤ p i * (x i)^2 ∧ p i * (x i)^2 ≤ total p x := by
  exact ⟨by positivity [hp i], Finset.single_le_sum
    (fun j _ => mul_nonneg (hp j) (sq_nonneg _)) (Finset.mem_univ i)⟩

private theorem bump_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (i : Fin n) (x : Fin n → ℝ) (t : ℝ) : 0 ≤ bump p i x t := by
  unfold bump
  positivity [hp i]

private theorem bump_inner_time {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (i : Fin n) (x : Fin n → ℝ) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (bump p i x t)) =
      ENNReal.ofReal (p i * (x i)^2 / total p x) := by
  have hbound := total_bounds hp i x
  have htot := hbound.1.trans hbound.2
  rcases htot.eq_or_lt with he | hd
  · have hzero : p i * (x i)^2 = 0 := le_antisymm (hbound.2.trans_eq he.symm) hbound.1
    simp [bump, hzero]
  have hti : IntegrableOn (fun t => bump p i x t) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(total p x)) (neg_lt_zero.mpr hd) 0).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hti
    (Filter.Eventually.of_forall (bump_nonneg hp i x))]
  unfold bump
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hd) 0]
  simp [div_eq_mul_inv]

private theorem bump_inner_space {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (i : Fin n) (t : ℝ) (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (bump p i x t) ∂law n) =
      ENNReal.ofReal (p i * kernel p i t) := by
  have hbound (x : Fin n → ℝ) : bump p i x t ≤ 1/t := by
    have htots := total_bounds hp i x
    have htot := htots.1.trans htots.2
    have he : total p x * t ≤ Real.exp (total p x*t) := by
      linarith [Real.add_one_le_exp (total p x*t)]
    have hle : total p x * Real.exp (-(total p x)*t) ≤ 1/t := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      rw [div_le_div_iff₀ (Real.exp_pos _) ht]
      simpa using he
    exact (mul_le_mul_of_nonneg_right htots.2 (Real.exp_pos _).le).trans hle
  have hint : Integrable (fun x => bump p i x t) (law n) := by
    refine (integrable_const (1/t : ℝ)).mono' (by unfold bump total; fun_prop) ?_
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (bump_nonneg hp i x t)]
    exact hbound x
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => bump_nonneg hp i x t)]
  congr 1
  let F (j : Fin n) (x : ℝ) := (if j = i then x^2 else 1) * Real.exp (-p j*t*x^2)
  have hprod (x : Fin n → ℝ) : bump p i x t = p i * ∏ j, F j (x j) := by
    unfold bump total
    rw [← Finset.sum_neg_distrib, Finset.sum_mul, Real.exp_sum]
    dsimp [F]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' _ i, if_pos (Finset.mem_univ i)]
    rw [mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    ring
  simp_rw [hprod, integral_const_mul, integral_fintype_prod_eq_prod]
  unfold kernel
  congr 1
  have hj (j : Fin n) : (∫ x : ℝ, F j x ∂gaussianReal 0 1) =
      (if j = i then (scale (p j) t)⁻¹ else 1) * (Real.sqrt (scale (p j) t))⁻¹ := by
    dsimp [F]
    split_ifs with h
    · exact (tilted_gaussians _ _ (hp j) ht.le).2
    · simpa using (tilted_gaussians _ _ (hp j) ht.le).1
  simp_rw [hj, Finset.prod_mul_distrib, Finset.prod_ite_eq' _ i, if_pos (Finset.mem_univ i), scale]

private theorem share_integral {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (i : Fin n)
    (hg : IntegrableOn (kernel p i) (Ioi 0)) :
    share p i = p i * ∫ t in Ioi 0, kernel p i t := by
  have hrat (x : Fin n → ℝ) : 0 ≤ p i * (x i)^2 / total p x ∧
      p i * (x i)^2 / total p x ≤ 1 := by
    obtain ⟨h₁, h₂⟩ := total_bounds hp i x
    have htot := h₁.trans h₂
    exact ⟨div_nonneg h₁ htot, div_le_one_of_le₀ h₂ htot⟩
  have hint : Integrable (fun x : Fin n → ℝ => p i * (x i)^2 / total p x) (law n) := by
    have hmeas : Measurable (fun x : Fin n → ℝ => p i * (x i)^2 / total p x) := by
      unfold total
      fun_prop
    refine (integrable_const (1:ℝ)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (hrat x).1]
    exact (hrat x).2
  have hmeas : Measurable (Function.uncurry fun x t => ENNReal.ofReal (bump p i x t)) := by
    unfold Function.uncurry bump total
    fun_prop
  have he : ENNReal.ofReal (share p i) = ENNReal.ofReal (p i * ∫ t in Ioi 0, kernel p i t) := calc
    _ = ∫⁻ x, ENNReal.ofReal (p i * (x i)^2 / total p x) ∂law n :=
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => (hrat x).1)
    _ = ∫⁻ x : Fin n → ℝ, (∫⁻ t : ℝ in Ioi (0:ℝ), ENNReal.ofReal (bump p i x t)) ∂law n := by
      simp_rw [bump_inner_time hp i]
    _ = ∫⁻ t : ℝ in Ioi (0:ℝ), ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (bump p i x t) ∂law n :=
      lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ t : ℝ in Ioi (0:ℝ), ENNReal.ofReal (p i * kernel p i t) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact bump_inner_space hp i t ht
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hg.const_mul _)
        (Filter.Eventually.of_forall fun t => mul_nonneg (hp i) (kernel_nonneg p i t)),
        integral_const_mul]
  have hpos : 0 ≤ share p i := integral_nonneg fun x => (hrat x).1
  have hpos' : 0 ≤ p i * ∫ t in Ioi 0, kernel p i t :=
    mul_nonneg (hp i) (integral_nonneg (kernel_nonneg p i))
  exact (ENNReal.ofReal_eq_ofReal_iff hpos hpos').1 he

theorem solution :
    ∀ (n : ℕ) (p : Fin n → ℝ) (i : Fin n), (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
      (p i = 0 → share p i = 0) ∧
      (0 < p i → ∃ K : ℕ, 1 ≤ p i * (2:ℝ)^K) ∧
      ∀ K : ℕ, 1 ≤ p i * (2:ℝ)^K →
        approximate p i K / 2 ≤ share p i ∧
        share p i ≤ (Real.exp 3 + 7) * approximate p i K := by
  intro n p i hp hsum
  refine ⟨fun hz => by simp [share, hz], ?_, ?_⟩
  · intro hi
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (1 / p i) (by norm_num : (1:ℝ) < 2)
    exact ⟨K, by simpa [mul_comm] using (div_le_iff₀ hi).1 hK.le⟩
  · intro K hcut
    obtain ⟨hint, hlower, hupper⟩ := quadrature hp hsum K hcut
    rw [share_integral hp i hint]
    unfold approximate
    constructor
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hlower (hp i)
    · exact (mul_le_mul_of_nonneg_left hupper (hp i)).trans_eq
        (by ring)

end MO474696

theorem OMA.solution : type_of% @OMA.S_mo_474696.main := MO474696.solution
