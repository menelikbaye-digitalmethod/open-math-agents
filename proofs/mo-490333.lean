import OMAStatements.S_mo_490333
import Mathlib

open Filter Set Polynomial
open scoped Topology

namespace MO490333

noncomputable def PQ : ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (C (-1), 1)
  | n + 1 => (C (1/2) * (PQ n).2 + X * (PQ n).1, (PQ n).2 + C (1/2) * X * (PQ n).1)

noncomputable def Bf (n : ℕ) (z : ℂ) : ℂ := (PQ n).1.eval z / (PQ n).2.eval z

noncomputable def ff (z : ℂ) : ℂ := 1 / ((z ^ 2 - z + 1) ^ (1 / 2 : ℂ) + 1 - z)

lemma key (a b : ℂ) :
    ‖b + (1/2) * a‖^2 - ‖(1/2) * b + a‖^2 = (3/4) * (‖b‖^2 - ‖a‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

lemma para (w s : ℂ) : ‖w + s‖^2 + ‖w - s‖^2 = 2 * (‖w‖^2 + ‖s‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

lemma PQ_deg (n : ℕ) : (PQ n).1.natDegree ≤ n ∧ (PQ n).2.natDegree ≤ n := by
  induction n with
  | zero => simp [PQ]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hX : (X * (PQ n).1).natDegree ≤ n + 1 := by
      refine natDegree_mul_le.trans ?_
      have := natDegree_X_le (R := ℂ)
      omega
    constructor
    · show (C (1/2) * (PQ n).2 + X * (PQ n).1).natDegree ≤ n + 1
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by omega)) hX
    · show ((PQ n).2 + C (1/2) * X * (PQ n).1).natDegree ≤ n + 1
      refine natDegree_add_le_of_degree_le (by omega) ?_
      rw [mul_assoc]
      exact (natDegree_C_mul_le _ _).trans hX

lemma PQ_e1 (n : ℕ) (z : ℂ) :
    (PQ (n+1)).1.eval z = (1/2) * (PQ n).2.eval z + z * (PQ n).1.eval z := by
  simp [PQ]

lemma PQ_e2 (n : ℕ) (z : ℂ) :
    (PQ (n+1)).2.eval z = (PQ n).2.eval z + (1/2) * (z * (PQ n).1.eval z) := by
  simp [PQ, mul_assoc]

lemma PQ_inv (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (PQ n).2.eval z ≠ 0 ∧ ‖(PQ n).1.eval z‖ ≤ ‖(PQ n).2.eval z‖ ∧
      (‖z‖ = 1 → ‖(PQ n).1.eval z‖ = ‖(PQ n).2.eval z‖) := by
  induction n with
  | zero => simp [PQ]
  | succ n ih =>
    obtain ⟨hq, hle, heq⟩ := ih
    rw [PQ_e1, PQ_e2]
    generalize (PQ n).1.eval z = p at *
    generalize (PQ n).2.eval z = q at *
    have hk := key (z * p) q
    have hzp : ‖z * p‖ ≤ ‖q‖ := by
      rw [norm_mul]
      nlinarith [norm_nonneg z, norm_nonneg p]
    have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have h1 : q = -((1/2) * (z * p)) := by linear_combination h0
      have h3 : ‖q‖ = (1/2) * ‖z * p‖ := by
        conv_lhs => rw [h1]
        rw [norm_neg, norm_mul]
        norm_num
      linarith
    · have h4 : ‖(1/2) * q + z * p‖^2 ≤ ‖q + (1/2) * (z * p)‖^2 := by
        nlinarith [norm_nonneg (z*p)]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h4
    · intro h1
      have h2 : ‖z * p‖ = ‖q‖ := by rw [norm_mul, h1, one_mul]; exact heq h1
      rw [h2] at hk
      have h4 : ‖(1/2) * q + z * p‖^2 ≤ ‖q + (1/2) * (z * p)‖^2 := by linarith
      have h5 : ‖q + (1/2) * (z * p)‖^2 ≤ ‖(1/2) * q + z * p‖^2 := by linarith
      exact le_antisymm
        ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h4)
        ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h5)

lemma Bf_le (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖Bf n z‖ ≤ 1 := by
  obtain ⟨hq, hle, -⟩ := PQ_inv n z hz
  unfold Bf
  rw [norm_div]
  exact (div_le_one (norm_pos_iff.mpr hq)).mpr hle

lemma Bf_norm (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : ‖Bf n z‖ = 1 := by
  obtain ⟨hq, -, heq⟩ := PQ_inv n z hz.le
  unfold Bf
  rw [norm_div, heq hz]
  exact div_self (norm_pos_iff.mpr hq).ne'

lemma Bf_step (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Bf (n+1) z = (1/2 + z * Bf n z) / (1 + (1/2) * (z * Bf n z)) := by
  have hq := (PQ_inv n z hz).1
  have hq1 := (PQ_inv (n+1) z hz).1
  rw [PQ_e2] at hq1
  unfold Bf
  rw [PQ_e1, PQ_e2]
  generalize (PQ n).1.eval z = p at *
  generalize (PQ n).2.eval z = q at *
  have e : 1 + (1/2) * (z * (p / q)) = (q + (1/2) * (z * p)) / q := by
    field_simp
  have hden : 1 + (1/2) * (z * (p / q)) ≠ 0 := by
    rw [e]; exact div_ne_zero hq1 hq
  rw [div_eq_div_iff hq1 hden]
  field_simp

lemma PQ_one (n : ℕ) : (PQ n).1.eval 1 = -(PQ n).2.eval 1 := by
  induction n with
  | zero => simp [PQ]
  | succ n ih => rw [PQ_e1, PQ_e2, ih]; ring

lemma Bf_one (n : ℕ) : Bf n 1 = -1 := by
  unfold Bf
  rw [PQ_one, neg_div, div_self (PQ_inv n 1 (by simp)).1]

lemma Bf_an (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ (Bf n) z := by
  show AnalyticAt ℂ (fun z => (PQ n).1.eval z / (PQ n).2.eval z) z
  exact ((PQ n).1.differentiable.analyticAt z).div ((PQ n).2.differentiable.analyticAt z)
    (PQ_inv n z hz).1

lemma sq_w (z : ℂ) : ((z ^ 2 - z + 1) ^ (1 / 2 : ℂ)) ^ 2 = z ^ 2 - z + 1 := by
  have := Complex.cpow_nat_inv_pow (z ^ 2 - z + 1) (n := 2) (by norm_num)
  simpa using this

lemma den_ne (z : ℂ) : (z ^ 2 - z + 1) ^ (1 / 2 : ℂ) + 1 - z ≠ 0 := by
  intro h
  have hw : (z ^ 2 - z + 1) ^ (1 / 2 : ℂ) = z - 1 := by linear_combination h
  have h2 := sq_w z
  rw [hw] at h2
  have hz : z = 0 := by linear_combination (-1 : ℂ) * h2
  rw [hz] at hw
  revert hw
  norm_num

lemma ff_quad (z : ℂ) : (1/2) * z * ff z ^ 2 + (1 - z) * ff z - 1/2 = 0 := by
  have hd := den_ne z
  have h2 := sq_w z
  unfold ff
  generalize (z ^ 2 - z + 1) ^ (1 / 2 : ℂ) = w at *
  have h3 : (1/2) * z + (1 - z) * (w + 1 - z) - (1/2) * (w + 1 - z)^2 = 0 := by
    linear_combination (-1/2 : ℂ) * h2
  have e : (1/2) * z * (1 / (w + 1 - z)) ^ 2 + (1 - z) * (1 / (w + 1 - z)) - 1/2
      = ((1/2) * z + (1 - z) * (w + 1 - z) - (1/2) * (w + 1 - z)^2) / (w + 1 - z)^2 := by
    field_simp
  rw [e, h3, zero_div]

lemma ff_fix (z : ℂ) (h : 1 + (1/2) * (z * ff z) ≠ 0) :
    ff z = (1/2 + z * ff z) / (1 + (1/2) * (z * ff z)) := by
  rw [eq_div_iff h]
  linear_combination ff_quad z

lemma ff_zero : ff 0 = 1/2 := by
  unfold ff
  norm_num

lemma ff_one : ff 1 = 1 := by
  unfold ff
  norm_num

lemma slit_disk (z : ℂ) (h : ‖z‖ < 1) : z ^ 2 - z + 1 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  by_cases him : (z ^ 2 - z + 1).im = 0
  · left
    simp [pow_two] at him ⊢
    have h3 : z.im * (2 * z.re - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h0 | h0
    · rw [h0]; nlinarith [sq_nonneg (z.re - 1/2)]
    · have h4 : z.re = 1/2 := by linarith
      rw [h4] at h2 ⊢; nlinarith
  · right; exact him

lemma near_re (z : ℂ) (h : ‖z - 1‖ < 1/4) : (z.re - 1) ^ 2 + z.im ^ 2 < 1/16 := by
  have h2 : ‖z - 1‖ ^ 2 < 1/16 := by nlinarith [norm_nonneg (z - 1)]
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  simp at h2
  nlinarith

lemma slit_near (z : ℂ) (h : ‖z - 1‖ < 1/4) : z ^ 2 - z + 1 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have h2 := near_re z h
  left
  simp [pow_two]
  nlinarith [sq_nonneg (z.re - 1/2), sq_nonneg z.im, sq_nonneg (z.re-1)]

lemma ff_an (z : ℂ) (hz : z ^ 2 - z + 1 ∈ Complex.slitPlane) : AnalyticAt ℂ ff z := by
  show AnalyticAt ℂ (fun z : ℂ => 1 / ((z ^ 2 - z + 1) ^ (1 / 2 : ℂ) + 1 - z)) z
  have h1 : AnalyticAt ℂ (fun z:ℂ => z^2 - z + 1) z := by fun_prop
  have h2 : AnalyticAt ℂ (fun z:ℂ => (z^2 - z + 1)^(1/2:ℂ)) z := h1.cpow analyticAt_const hz
  exact analyticAt_const.div ((h2.add analyticAt_const).sub analyticAt_id) (den_ne z)

lemma strict (a : ℂ) (ha : ‖a‖ < 1) :
    1 + (1/2) * a ≠ 0 ∧ ‖(1/2 + a) / (1 + (1/2) * a)‖ < 1 := by
  have hk := key a 1
  rw [mul_one, norm_one] at hk
  have h1 : ‖(1/2 : ℂ) + a‖ ^ 2 < ‖1 + (1/2) * a‖ ^ 2 := by
    nlinarith [norm_nonneg a]
  have h2 : ‖(1/2 : ℂ) + a‖ < ‖1 + (1/2) * a‖ :=
    (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h1
  have h3 : 0 < ‖1 + (1/2) * a‖ := lt_of_le_of_lt (norm_nonneg _) h2
  refine ⟨norm_pos_iff.mp h3, ?_⟩
  rw [norm_div, div_lt_one h3]
  exact h2

lemma ff_le (z : ℂ) (hz : ‖z‖ < 1) : ‖ff z‖ ≤ 1 := by
  by_contra hcon
  push_neg at hcon
  have hsmall : ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → ‖(t : ℂ) * z‖ < 1 := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg z, mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg z)]
  have hcont : ContinuousOn (fun t : ℝ => ‖ff ((t : ℂ) * z)‖) (Icc 0 1) := by
    intro t ht
    have hc : ContinuousAt ff ((t:ℂ) * z) := (ff_an _ (slit_disk _ (hsmall t ht))).continuousAt
    have h5 : ContinuousAt (fun t : ℝ => (t:ℂ) * z) t := by fun_prop
    have h6 : ContinuousAt (fun t : ℝ => ‖ff ((t : ℂ) * z)‖) t :=
      (ContinuousAt.comp (f := fun t : ℝ => (t:ℂ) * z) hc h5).norm
    exact h6.continuousWithinAt
  have hiv := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hcont
  have hmem : (1:ℝ) ∈ Icc (‖ff (((0:ℝ):ℂ) * z)‖) (‖ff (((1:ℝ):ℂ) * z)‖) := by
    constructor
    · have e0 : ((0:ℝ):ℂ) * z = 0 := by simp
      rw [e0, ff_zero]; norm_num
    · have e1 : ((1:ℝ):ℂ) * z = z := by simp
      rw [e1]; exact hcon.le
  obtain ⟨t, ht, hft⟩ := hiv hmem
  have hft2 : ‖ff ((t:ℂ) * z)‖ = 1 := hft
  have hlt := hsmall t ht
  generalize (t:ℂ) * z = y at *
  have ha : ‖y * ff y‖ < 1 := by rw [norm_mul, hft2, mul_one]; exact hlt
  obtain ⟨hne, hs⟩ := strict _ ha
  rw [← ff_fix y hne] at hs
  linarith

lemma ab_one (A B : ℝ) (h1 : A + B = 2) (h2 : A * B = 1) : A = 1 := by
  have hB : B = 2 - A := by linarith
  subst hB
  have h3 : (A - 1)^2 = 0 := by linear_combination (-1 : ℝ) * h2
  have h4 := (pow_eq_zero_iff (two_ne_zero)).mp h3
  linarith

lemma ff_unit (z : ℂ) (hz : ‖z‖ = 1) (hn : ‖z - 1‖ < 1/4) : ‖ff z‖ = 1 := by
  have h2 := sq_w z
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h
    nlinarith
  have hn2 := near_re z hn
  have hre : 3/4 < z.re := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg z.im,
      mul_nonneg (by linarith : (0:ℝ) ≤ 3/4 - z.re) (by linarith : (0:ℝ) ≤ 5/4 - z.re)]
  have hD : z ^ 2 - z + 1 = ((2 * z.re - 1 : ℝ) : ℂ) * z := by
    apply Complex.ext <;> simp [pow_two] <;> nlinarith
  unfold ff
  generalize (z ^ 2 - z + 1) ^ (1 / 2 : ℂ) = w at *
  have hDn : ‖w‖ ^ 2 = 2 * z.re - 1 := by
    rw [← norm_pow, h2, hD, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hs : ‖1 - z‖ ^ 2 = 2 - 2 * z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    nlinarith
  have hsum : ‖w + (1 - z)‖ ^ 2 + ‖w - (1 - z)‖ ^ 2 = 2 := by
    rw [para, hDn, hs]; ring
  have hprod : ‖w + (1 - z)‖ ^ 2 * ‖w - (1 - z)‖ ^ 2 = 1 := by
    rw [← mul_pow, ← norm_mul]
    have e : (w + (1 - z)) * (w - (1 - z)) = z := by linear_combination h2
    rw [e, hz]; norm_num
  have ha := ab_one _ _ hsum hprod
  have ha1 : ‖w + (1 - z)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp ha
  have e : w + 1 - z = w + (1 - z) := by ring
  rw [norm_div, norm_one, e, ha1]
  norm_num

lemma alg (z F G : ℂ) (e1 : F * (1 + 1/2*(z*F)) = 1/2 + z*F)
    (d1 : 1 + 1/2*(z*F) ≠ 0) (d2 : 1 + 1/2*(z*G) ≠ 0) :
    F - (1/2 + z*G)/(1 + 1/2*(z*G))
      = z * (F - G) * (3/4 / ((1 + 1/2*(z*F)) * (1 + 1/2*(z*G)))) := by
  have hdd : (1 + 1/2*(z*F)) * (1 + 1/2*(z*G)) ≠ 0 := mul_ne_zero d1 d2
  have a1 : F - (1/2 + z*G)/(1 + 1/2*(z*G))
      = (F * (1 + 1/2*(z*G)) - (1/2 + z*G)) / (1 + 1/2*(z*G)) := by
    rw [eq_div_iff d2, sub_mul, div_mul_cancel₀ _ d2]
  have a2 : z * (F - G) * (3/4 / ((1 + 1/2*(z*F)) * (1 + 1/2*(z*G))))
      = (z * (F - G) * (3/4)) / ((1 + 1/2*(z*F)) * (1 + 1/2*(z*G))) := by
    ring
  rw [a1, a2, div_eq_div_iff d2 hdd]
  linear_combination ((1 + 1/2*(z*G))^2) * e1

lemma diff_fact (n : ℕ) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), ff z - Bf n z = z ^ n * h z := by
  have hfa : AnalyticAt ℂ ff 0 := ff_an 0 (slit_disk 0 (by simp))
  induction n with
  | zero =>
    exact ⟨fun z => ff z - Bf 0 z, hfa.sub (Bf_an 0 0 (by simp)),
      Eventually.of_forall (fun z => by simp)⟩
  | succ n ih =>
    obtain ⟨h, hh, he⟩ := ih
    have hba : AnalyticAt ℂ (Bf n) 0 := Bf_an n 0 (by simp)
    have a1 : AnalyticAt ℂ (fun z => 1 + 1/2 * (z * ff z)) 0 :=
      analyticAt_const.add (analyticAt_const.mul (analyticAt_id.mul hfa))
    have a2 : AnalyticAt ℂ (fun z => 1 + 1/2 * (z * Bf n z)) 0 :=
      analyticAt_const.add (analyticAt_const.mul (analyticAt_id.mul hba))
    have a3 : AnalyticAt ℂ
        (fun z => (3/4 : ℂ) / ((1 + 1/2 * (z * ff z)) * (1 + 1/2 * (z * Bf n z)))) 0 :=
      analyticAt_const.div (a1.mul a2) (by simp)
    refine ⟨fun z => h z * ((3/4 : ℂ) / ((1 + 1/2 * (z * ff z)) * (1 + 1/2 * (z * Bf n z)))),
      hh.mul a3, ?_⟩
    have hball : ∀ᶠ z in 𝓝 (0:ℂ), ‖z‖ < 1 := by
      have := Metric.ball_mem_nhds (0:ℂ) one_pos
      filter_upwards [this] with z hz
      simpa using hz
    filter_upwards [he, hball] with z hz hlt
    have hf1 := ff_le z hlt
    have hb1 := Bf_le n z hlt.le
    have n1 : ‖z * ff z‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg (ff z)]
    have n2 : ‖z * Bf n z‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg (Bf n z)]
    have d1 := (strict _ n1).1
    have d2 := (strict _ n2).1
    have e1 : ff z * (1 + 1/2*(z*ff z)) = 1/2 + z*ff z := by
      linear_combination ff_quad z
    rw [Bf_step n z hlt.le, alg z (ff z) (Bf n z) e1 d1 d2, hz]
    ring

lemma taylor (n j : ℕ) (hj : j < n) : iteratedDeriv j (Bf n) 0 = iteratedDeriv j ff 0 := by
  obtain ⟨h, hh, he⟩ := diff_fact n
  have hfa : AnalyticAt ℂ ff 0 := ff_an 0 (slit_disk 0 (by simp))
  have hba : AnalyticAt ℂ (Bf n) 0 := Bf_an n 0 (by simp)
  have hsub : AnalyticAt ℂ (ff - Bf n) 0 := hfa.sub hba
  have hord : (n : ℕ∞) ≤ analyticOrderAt (ff - Bf n) 0 := by
    rw [natCast_le_analyticOrderAt hsub]
    refine ⟨h, hh, ?_⟩
    filter_upwards [he] with z hz
    simp [hz]
  have h0 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hsub).mp hord j hj
  rw [iteratedDeriv_sub hfa.contDiffAt hba.contDiffAt] at h0
  exact (sub_eq_zero.mp h0).symm

lemma Bf_blaschke (n : ℕ) : OMA.S_mo_490333.IsBlaschkeAtMost n (Bf n) := by
  unfold OMA.S_mo_490333.IsBlaschkeAtMost
  exact ⟨(PQ n).1, (PQ n).2, (PQ_deg n).1, (PQ_deg n).2,
    fun z hz => ⟨(PQ_inv n z hz).1, rfl⟩, fun z hz => Bf_norm n z hz⟩

end MO490333

open MO490333
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490333.main) := by
  intro H
  have hV : ∀ z : ℂ, z ∈ Metric.ball (1:ℂ) (1/4) → ‖z - 1‖ < 1/4 := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    exact hz
  have h := H ff (Metric.ball 1 (1/4)) Bf Metric.isOpen_ball
    (fun z hz => ⟨ff_an z (slit_disk z hz), ff_le z hz⟩)
    (fun z hzV hz => ⟨(ff_an z (slit_near z (hV z hzV))).continuousAt.continuousWithinAt,
      ff_unit z hz (hV z hzV)⟩)
    Bf_blaschke
    (fun n j hj => taylor n j hj)
    {1} isCompact_singleton (by simp)
    (by
      intro z hz _
      rw [Set.mem_singleton_iff] at hz
      subst hz
      simp)
  have ht := h.tendsto_at (Set.mem_singleton (1:ℂ))
  simp only [Bf_one, ff_one] at ht
  have h1 := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at h1
