import OMAReductions.R_mo_514686_R1
import Mathlib

open scoped BigOperators Interval
open Complex Polynomial

namespace OMA.R_mo_514686_R1

private lemma prod_root_factors {n : ℕ} [NeZero n] {η : ℂ}
    (hη : IsPrimitiveRoot η n) (hn : Odd n) (x y : ℂ) :
    (∏ j : Fin n, (x + η ^ (j : ℕ) * y)) = x ^ n + y ^ n := by
  classical
  have hn₀ : 0 < n := NeZero.pos n
  have hroots : nthRootsFinset n (1 : ℂ) =
      Finset.univ.image (fun j : Fin n => η ^ (j : ℕ)) := by
    ext z
    rw [mem_nthRootsFinset hn₀, Finset.mem_image]
    constructor
    · intro hz
      obtain ⟨j, hj, hjz⟩ := hη.eq_pow_of_pow_eq_one hz
      exact ⟨⟨j, hj⟩, Finset.mem_univ _, hjz⟩
    · rintro ⟨j, -, rfl⟩
      rw [← pow_mul, Nat.mul_comm, pow_mul, hη.pow_eq_one, one_pow]
  have hpoly := X_pow_sub_one_eq_prod hn₀ hη
  rw [hroots, Finset.prod_image (fun i _ j _ hij =>
    Fin.ext (hη.pow_inj i.isLt j.isLt hij))] at hpoly
  by_cases hy : y = 0
  · simp [hy, NeZero.ne n]
  have heval := congrArg (eval (x / -y)) hpoly
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at heval
  calc
    (∏ j : Fin n, (x + η ^ (j : ℕ) * y)) =
        ∏ j : Fin n, (-y * (x / -y - η ^ (j : ℕ))) := by
      apply Finset.prod_congr rfl
      intro j _
      field_simp
      ring
    _ = (-y) ^ n * ((x / -y) ^ n - 1) := by
      rw [Finset.prod_mul_distrib, ← heval]
      simp
    _ = x ^ n + y ^ n := by
      rw [mul_sub, ← mul_pow, mul_div_cancel₀ _ (neg_ne_zero.mpr hy), mul_one, hn.neg_pow]
      ring

private lemma exists_exterior_root (u : ℝ) (a : ℂ) :
    ∃ w : ℂ, w ^ 2 - 2 * (u : ℂ) * w + a ^ 2 = 0 ∧ u ≤ w.re := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((u : ℂ) ^ 2 - a ^ 2) zero_lt_two
  by_cases h : 0 ≤ s.re
  · refine ⟨(u : ℂ) + s, ?_, ?_⟩
    · linear_combination hs
    · simpa only [add_re, ofReal_re, le_add_iff_nonneg_right] using h
  · refine ⟨(u : ℂ) - s, ?_, ?_⟩
    · linear_combination hs
    · simpa only [sub_re, ofReal_re, le_sub_self_iff] using le_of_lt (lt_of_not_ge h)

private lemma exterior_root_unique {u : ℝ} {a v w : ℂ} (ha : ‖a‖ = 1)
    (hv : v ^ 2 - 2 * (u : ℂ) * v + a ^ 2 = 0)
    (hw : w ^ 2 - 2 * (u : ℂ) * w + a ^ 2 = 0)
    (hv₁ : 1 < ‖v‖) (hw₁ : 1 < ‖w‖) : v = w := by
  by_contra hne
  have hfactor : (v - w) * (v + w - 2 * (u : ℂ)) = 0 := by
    linear_combination hv - hw
  have hsum : v + w - 2 * (u : ℂ) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hne)
  have hprod : v * w = a ^ 2 := by
    linear_combination v * hsum - hv
  have hnorm := congrArg norm hprod
  rw [norm_mul, norm_pow, ha, one_pow] at hnorm
  nlinarith

private lemma conj_primitive_pow {n : ℕ} [NeZero n] {η : ℂ}
    (hη : IsPrimitiveRoot η n) (j : Fin n) :
    η ^ ((-j : Fin n) : ℕ) = starRingEnd ℂ (η ^ (j : ℕ)) := by
  rw [← Complex.inv_eq_conj (by rw [norm_pow, hη.norm'_eq_one (NeZero.ne n), one_pow])]
  by_cases hj : j = 0
  · simp [hj]
  · have hprod : η ^ ((-j : Fin n) : ℕ) * η ^ (j : ℕ) = 1 := by
      rw [Fin.val_neg, if_neg hj, ← pow_add, Nat.sub_add_cancel j.isLt.le, hη.pow_eq_one]
    exact eq_inv_of_mul_eq_one_left hprod

/-- Conjugate pairs contribute positive products, and fixed points are positive real numbers. -/
private lemma prod_eq_prod_norm {n : ℕ} [NeZero n] (w : Fin n → ℂ)
    (hre : ∀ j, 0 < (w j).re) (hconj : ∀ j, w (-j) = starRingEnd ℂ (w j)) :
    (∏ j, w j) = ((∏ j, ‖w j‖ : ℝ) : ℂ) := by
  let f (j : Fin n) : ℂ := w j / (‖w j‖ : ℂ)
  have hnorm (j : Fin n) : 0 < ‖w j‖ := (hre j).trans_le (Complex.re_le_norm _)
  have hf (j : Fin n) : ‖f j‖ = 1 := by
    change ‖w j / (‖w j‖ : ℂ)‖ = 1
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (hnorm j).ne']
  have hfconj (j : Fin n) : f (-j) = starRingEnd ℂ (f j) := by
    simp [f, hconj]
  have hprod : ∏ j, f j = 1 := by
    refine Finset.prod_ninvolution Neg.neg ?_ ?_ (fun _ => Finset.mem_univ _) neg_neg
    · intro j
      rw [hfconj, Complex.mul_conj', hf]
      simp
    · intro j hj heq
      have hreal : ((w j).re : ℂ) = w j :=
        Complex.conj_eq_iff_re.mp ((hconj j).symm.trans (congrArg w heq))
      apply hj
      change w j / (‖w j‖ : ℂ) = 1
      rw [← hreal, Complex.norm_of_nonneg (hre j).le]
      exact div_self (Complex.ofReal_ne_zero.mpr (hre j).ne')
  change (∏ j, w j / (‖w j‖ : ℂ)) = 1 at hprod
  rw [Finset.prod_div_distrib, ← Complex.ofReal_prod] at hprod
  exact (div_eq_one_iff_eq (by
    exact Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun j _ => hnorm j).ne')).mp hprod

/-- Conjugating the factor involving the conjugate of `z` gives a linear factor in `z` with the same norm. -/
private lemma norm_quadratic_factor {u : ℝ} {a w z : ℂ}
    (hw : w ^ 2 - 2 * (u : ℂ) * w + a ^ 2 = 0) (hw₀ : w ≠ 0) (hz : ‖z‖ = 1) :
    ‖w / 2 * (1 + a / w * z) * (1 + starRingEnd ℂ (a / w) * z)‖ =
      ‖(u : ℂ) + a * (z.re : ℂ)‖ := by
  have hzprod : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  have hsum : w + a ^ 2 / w = 2 * (u : ℂ) := by
    field_simp
    linear_combination hw
  have hnorm : ‖1 + starRingEnd ℂ (a / w) * z‖ = ‖1 + a / w * starRingEnd ℂ z‖ := by
    rw [← Complex.norm_conj (1 + a / w * starRingEnd ℂ z)]
    simp
  calc
    ‖w / 2 * (1 + a / w * z) * (1 + starRingEnd ℂ (a / w) * z)‖ =
        ‖w / 2 * (1 + a / w * z) * (1 + a / w * starRingEnd ℂ z)‖ := by
      rw [norm_mul, hnorm, ← norm_mul]
    _ = ‖(u : ℂ) + a * (z.re : ℂ)‖ := by
      congr 1
      rw [Complex.re_eq_add_conj]
      calc
        w / 2 * (1 + a / w * z) * (1 + a / w * starRingEnd ℂ z) =
            (w + a ^ 2 * (z * starRingEnd ℂ z) / w) / 2 +
              a * ((z + starRingEnd ℂ z) / 2) := by
          field_simp
          ring
        _ = _ := by rw [hzprod, mul_one, hsum]; ring

private lemma add_pow_pos {α x : ℝ} (hα : 1 < α) (hx : |x| ≤ 1) (n : ℕ) :
    0 < α + x ^ n := by
  have h : |x ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hx
  linarith [(abs_le.mp h).1]

private lemma circle_average_zero {n : ℕ} {α : ℝ} (hα : 1 < α)
    (hint : ∫ t in 0..Real.pi, Real.log (α + Real.cos t ^ n) = 0) :
    Real.circleAverage (fun z : ℂ => Real.log (α + z.re ^ n)) 0 1 = 0 := by
  let f (t : ℝ) := Real.log (α + Real.cos t ^ n)
  have hc : Continuous f :=
    (show Continuous (fun t : ℝ => α + Real.cos t ^ n) by fun_prop).log
      (fun t => (add_pow_pos hα (Real.abs_cos_le_one t) n).ne')
  have hneg : ∫ t in -Real.pi..0, f t = 0 := by
    simpa only [f, Real.cos_neg, neg_zero, hint] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) f).symm
  have hfull : ∫ t in -Real.pi..Real.pi, f t = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi), hneg]
    simpa only [zero_add, f] using hint
  rw [Real.circleAverage_eq_integral_add (-Real.pi)]
  simp only [circleMap_zero_re, one_mul]
  change (2 * Real.pi)⁻¹ • (∫ t in 0..2 * Real.pi, f (t + -Real.pi)) = 0
  rw [intervalIntegral.integral_comp_add_right]
  have hend : 2 * Real.pi + -Real.pi = Real.pi := by ring
  simp only [zero_add, hend, hfull, smul_zero]

private lemma one_add_mul_ne_zero {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 + b * z ≠ 0 := by
  intro h
  have heq : b * z = -1 := by linear_combination h
  have hnorm := congrArg norm heq
  rw [norm_mul, norm_neg, norm_one] at hnorm
  exact ((mul_le_of_le_one_right (norm_nonneg b) hz).trans_lt hb).ne hnorm

private lemma norm_exterior_prod {n : ℕ} [NeZero n] {η : ℂ} {u α : ℝ}
    (hη : IsPrimitiveRoot η n) (hn : Odd n) (hα : 1 < α) (hu : u ^ n = α)
    (w : Fin n → ℂ) (hlarge : ∀ j, 1 < ‖w j‖)
    (hroot : ∀ j, w j ^ 2 - 2 * (u : ℂ) * w j + (η ^ (j : ℕ)) ^ 2 = 0)
    (hint : ∫ t in 0..Real.pi, Real.log (α + Real.cos t ^ n) = 0) :
    ‖∏ j, w j‖ = 2 ^ n := by
  let a (j : Fin n) : ℂ := η ^ (j : ℕ)
  let b (j : Fin n) : ℂ := a j / w j
  let F (z : ℂ) := ∏ j, w j / 2 * (1 + b j * z) * (1 + starRingEnd ℂ (b j) * z)
  have hw₀ (j : Fin n) : w j ≠ 0 :=
    norm_ne_zero_iff.mp (zero_lt_one.trans (hlarge j)).ne'
  have hb (j : Fin n) : ‖b j‖ < 1 := by
    change ‖η ^ (j : ℕ) / w j‖ < 1
    rw [norm_div, norm_pow, hη.norm'_eq_one (NeZero.ne n), one_pow, div_lt_iff₀
      (zero_lt_one.trans (hlarge j)), one_mul]
    exact hlarge j
  have ha : AnalyticOnNhd ℂ F (Metric.closedBall 0 |(1 : ℝ)|) := by
    apply Finset.analyticOnNhd_fun_prod
    intro j _
    unfold AnalyticOnNhd
    intro z _
    fun_prop
  have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) |(1 : ℝ)|, F z ≠ 0 := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by
      simpa only [mem_closedBall_iff_norm, sub_zero, abs_one] using hz
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact mul_ne_zero
      (mul_ne_zero (div_ne_zero (hw₀ j) two_ne_zero) (one_add_mul_ne_zero (hb j) hz'))
      (one_add_mul_ne_zero (by simpa only [Complex.norm_conj] using hb j) hz')
  have hmean := ha.circleAverage_log_norm_of_ne_zero hne
  have hcircle : Real.circleAverage (fun z => Real.log ‖F z‖) 0 1 =
      Real.circleAverage (fun z : ℂ => Real.log (α + z.re ^ n)) 0 1 := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hz' : ‖z‖ = 1 := by
      simpa only [mem_sphere_iff_norm, sub_zero, abs_one] using hz
    have hpos := add_pow_pos hα ((Complex.abs_re_le_norm z).trans_eq hz') n
    change Real.log ‖F z‖ = Real.log (α + z.re ^ n)
    apply congrArg Real.log
    calc
      ‖F z‖ = ∏ j, ‖(u : ℂ) + a j * (z.re : ℂ)‖ := by
        simp only [F, norm_prod]
        exact Finset.prod_congr rfl fun j _ => norm_quadratic_factor (hroot j) (hw₀ j) hz'
      _ = ‖∏ j, ((u : ℂ) + a j * (z.re : ℂ))‖ := (norm_prod _ _).symm
      _ = α + z.re ^ n := by
        change ‖∏ j : Fin n, ((u : ℂ) + η ^ (j : ℕ) * (z.re : ℂ))‖ = _
        rw [prod_root_factors hη hn, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
          ← Complex.ofReal_add, hu, Complex.norm_of_nonneg hpos.le]
  rw [hcircle, circle_average_zero hα hint] at hmean
  have hnorm : ‖F 0‖ = 1 :=
    Real.eq_one_of_pos_of_log_eq_zero
      (norm_pos_iff.mpr (hne 0 (by simp))) hmean.symm
  have hF0 : F 0 = (∏ j, w j) / 2 ^ n := by
    simp [F, Finset.prod_div_distrib]
  rw [hF0, norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by simp,
    div_eq_iff (by positivity : (2 : ℝ) ^ n ≠ 0), one_mul] at hnorm
  exact hnorm

end OMA.R_mo_514686_R1

open OMA.R_mo_514686_R1 in
theorem OMA.solution : OMA.R_mo_514686_R1.H1 := by
  classical
  intro n hn hn' α hpos hint
  have hn₀ : n ≠ 0 := by omega
  let : NeZero n := ⟨hn₀⟩
  have hα : 1 < α := by
    have h := hpos Real.pi ⟨Real.pi_pos.le, le_rfl⟩
    rw [Real.cos_pi, hn.neg_pow, one_pow] at h
    linarith
  let u := α ^ ((n : ℝ)⁻¹)
  have hu : u ^ n = α := Real.rpow_inv_natCast_pow (zero_lt_one.trans hα).le hn₀
  have hu₁ : 1 < u := by
    by_contra! h
    have h₀ : 0 ≤ u := Real.rpow_nonneg (zero_lt_one.trans hα).le _
    exact hα.not_ge (hu ▸ pow_le_one₀ h₀ h)
  let η := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n)
  have hη : IsPrimitiveRoot η n := Complex.isPrimitiveRoot_exp n hn₀
  choose w hw hre using
    fun j : Fin n => exists_exterior_root u (η ^ (j : ℕ))
  have hlarge (j : Fin n) : 1 < ‖w j‖ :=
    hu₁.trans_le ((hre j).trans (Complex.re_le_norm _))
  have hconj (j : Fin n) : w (-j) = starRingEnd ℂ (w j) := by
    refine exterior_root_unique
      (a := η ^ ((-j : Fin n) : ℕ))
      (by rw [norm_pow, hη.norm'_eq_one hn₀, one_pow]) (hw (-j)) ?_
      (hlarge (-j)) (by simpa only [Complex.norm_conj] using hlarge j)
    rw [conj_primitive_pow hη j]
    simpa only [map_sub, map_pow, map_mul, map_add, map_ofNat, Complex.conj_ofReal, map_zero]
      using congrArg (starRingEnd ℂ) (hw j)
  refine ⟨u, hu₁, hu, η ^ 2, hη.pow_of_coprime 2 hn.coprime_two_left, w, ?_, hlarge, ?_⟩
  · intro j
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact hw j
  · have hnorm := norm_exterior_prod hη hn hα hu w hlarge hw hint
    rw [prod_eq_prod_norm w (fun j => (zero_lt_one.trans hu₁).trans_le (hre j))
      hconj, ← norm_prod, hnorm]
    norm_cast
