import OMAStatements.S_mo_357089
import Mathlib

open MeasureTheory ProbabilityTheory Real

namespace H357
open OMA.S_mo_357089

noncomputable def G (l : ℝ) : ℝ := 1 / Real.sqrt (1 - 2 * l)

lemma intG (l : ℝ) (hl : l < 1/2) :
    ∫ x, Real.exp (l * x ^ 2) ∂(gaussianReal 0 1) = G l := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (l * x ^ 2)
      = (Real.sqrt (2 * π))⁻¹ * Real.exp (-(1/2 - l) * x ^ 2) := by
    intro x
    rw [gaussianPDFReal_def, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    · simp
    · push_cast; ring
  simp_rw [this]
  rw [integral_const_mul, integral_gaussian, G]
  have h1 : (0:ℝ) < 1/2 - l := by linarith
  have h2 : (0:ℝ) < 1 - 2 * l := by linarith
  have e1 : (1 - 2 * l) = 2 * (1/2 - l) := by ring
  rw [e1, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
  have : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have : 0 < Real.sqrt (1/2 - l) := Real.sqrt_pos.mpr h1
  have : 0 < Real.sqrt 2 := by positivity
  field_simp
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

lemma intG_integrable (l : ℝ) (hl : l < 1/2) :
    Integrable (fun x : ℝ => Real.exp (l * x ^ 2)) (gaussianReal 0 1) := by
  apply Integrable.of_integral_ne_zero
  rw [intG l hl, G]
  have h2 : (0:ℝ) < 1 - 2 * l := by linarith
  positivity

lemma expsum (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    Real.exp (l * ∑ i, x i ^ 2) = ∏ i, Real.exp (l * x i ^ 2) := by
  rw [Finset.mul_sum, Real.exp_sum]

lemma piG (n : ℕ) (l : ℝ) (hl : l < 1/2) :
    Integrable (fun x : Fin n → ℝ => Real.exp (l * ∑ i, x i ^ 2)) (stdGauss n) ∧
    ∫ x, Real.exp (l * ∑ i, x i ^ 2) ∂(stdGauss n) = G l ^ n := by
  simp_rw [expsum]
  constructor
  · exact Integrable.fintype_prod (f := fun _ y => Real.exp (l * y ^ 2))
      (fun _ => intG_integrable l hl)
  · rw [stdGauss, integral_fintype_prod_eq_pow (fun y => Real.exp (l * y ^ 2)), intG l hl]
    simp

lemma coordInt (n : ℕ) (i : Fin n) (f : ℝ → ℝ) (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x : Fin n → ℝ => f (x i)) (stdGauss n) ∧
    ∫ x, f (x i) ∂(stdGauss n) = ∫ y, f y ∂(gaussianReal 0 1) := by
  have hm := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  refine ⟨hm.integrable_comp_of_integrable hf, ?_⟩
  calc ∫ x, f (x i) ∂(stdGauss n)
      = ∫ y, f y ∂((stdGauss n).map (Function.eval i)) :=
        (integral_map hm.measurable.aemeasurable (by rw [stdGauss, hm.map_eq]; exact hf.aestronglyMeasurable)).symm
    _ = _ := by rw [stdGauss, hm.map_eq]

lemma coordMeas (n : ℕ) (i : Fin n) (s : Set ℝ) (hs : MeasurableSet s) :
    (stdGauss n).real {x | x i ∈ s} = (gaussianReal 0 1).real s := by
  have hm := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  rw [measureReal_def, measureReal_def]
  have := hm.measure_preimage hs.nullMeasurableSet
  exact congrArg ENNReal.toReal this

lemma lowTail (a h : ℝ) (ha : 0 ≤ a) (hh : 0 < h) :
    h * (1/3) * Real.exp (-(a + h) ^ 2 / 2) ≤ (gaussianReal 0 1).real (Set.Ioc a (a + h)) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ (by norm_num), ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ioc (fun x _ => gaussianPDFReal_nonneg _ _ x))]
  have key : ∀ x ∈ Set.Ioc a (a + h), (1/3) * Real.exp (-(a + h) ^ 2 / 2) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hpi : Real.sqrt (2 * π) ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [Real.pi_lt_d2]
    have hpos : 0 < Real.sqrt (2 * π) := by positivity
    apply mul_le_mul
    · rw [one_div]; exact inv_anti₀ hpos hpi
    · apply Real.exp_le_exp.mpr
      have : x ^ 2 ≤ (a + h) ^ 2 := by nlinarith [hx.1, hx.2]
      linarith
    · positivity
    · positivity
  calc h * (1/3) * Real.exp (-(a + h) ^ 2 / 2)
      = ∫ x in Set.Ioc a (a + h), (1/3) * Real.exp (-(a + h) ^ 2 / 2) := by
        rw [setIntegral_const]; simp [measureReal_def]; rw [ENNReal.toReal_ofReal (by linarith)]
        ring
    _ ≤ _ := by
        apply setIntegral_mono_on _ _ measurableSet_Ioc key
        · exact integrableOn_const (by simp)
        · exact (integrable_gaussianPDFReal _ _).integrableOn

lemma lp2 {n : ℕ} (x : Fin n → ℝ) : OMA.S_mo_357089.lpNorm 2 x = Real.sqrt (∑ i, x i ^ 2) := by
  rw [OMA.S_mo_357089.lpNorm, Real.sqrt_eq_rpow]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.rpow_two, sq_abs]

lemma lp_nonneg (p : ℝ) {n : ℕ} (x : Fin n → ℝ) : 0 ≤ OMA.S_mo_357089.lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)) _

lemma coord_le {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ OMA.S_mo_357089.lpNorm 500 x := by
  have h1 : |x i| = (|x i| ^ (500:ℝ)) ^ (1 / (500:ℝ)) := by
    rw [one_div, Real.rpow_rpow_inv (abs_nonneg _) (by norm_num)]
  rw [h1, OMA.S_mo_357089.lpNorm]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact Finset.single_le_sum (f := fun j => |x j| ^ (500:ℝ))
    (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)

lemma lp500_le (x : Fin 50 → ℝ) (R : ℝ) (hR : 0 ≤ R) (h : ∀ i, |x i| ≤ R) :
    OMA.S_mo_357089.lpNorm 500 x ≤ (11/10) * R := by
  have hs : ∑ i, |x i| ^ (500:ℝ) ≤ ((11/10) * R) ^ (500:ℝ) := by
    calc ∑ i, |x i| ^ (500:ℝ) ≤ ∑ _i : Fin 50, R ^ (500:ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          exact Real.rpow_le_rpow (abs_nonneg _) (h i) (by norm_num)
      _ = 50 * R ^ (500:ℝ) := by simp
      _ ≤ (11/10) ^ (500:ℝ) * R ^ (500:ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [show (500:ℝ) = ((500:ℕ):ℝ) by norm_num, Real.rpow_natCast]
          have := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/10 by norm_num) 500
          norm_num at this ⊢
          linarith
      _ = _ := by rw [Real.mul_rpow (by norm_num) hR]
  rw [OMA.S_mo_357089.lpNorm]
  calc (∑ i, |x i| ^ (500:ℝ)) ^ (1 / (500:ℝ)) ≤ (((11/10) * R) ^ (500:ℝ)) ^ (1 / (500:ℝ)) :=
        Real.rpow_le_rpow (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)) hs
          (by norm_num)
    _ = _ := by rw [one_div, Real.rpow_rpow_inv (by positivity) (by norm_num)]

lemma coord_R {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ (((∑ j, Real.exp (3/8 * x j ^ 2)) / Real.exp 5 + 4) / (21/16) + 7/2) / 2 := by
  set W := ∑ j, Real.exp (3/8 * x j ^ 2)
  have hWi : Real.exp (3/8 * x i ^ 2) ≤ W :=
    Finset.single_le_sum (f := fun j => Real.exp (3/8 * x j ^ 2)) (fun j _ => (Real.exp_pos _).le)
      (Finset.mem_univ i)
  have hWpos : 0 < W := lt_of_lt_of_le (Real.exp_pos _) hWi
  have hlog : 3/8 * x i ^ 2 ≤ Real.log W := by
    rw [← Real.exp_le_exp, Real.exp_log hWpos]; exact hWi
  have hlog2 : Real.log W ≤ W / Real.exp 5 + 4 := by
    have := Real.log_le_sub_one_of_pos (div_pos hWpos (Real.exp_pos 5))
    rw [Real.log_div hWpos.ne' (Real.exp_pos 5).ne', Real.log_exp] at this
    linarith
  have hsq : x i ^ 2 = |x i| ^ 2 := (sq_abs _).symm
  nlinarith [sq_nonneg (|x i| - 7/2)]

lemma sqrt_lo (y : ℝ) (hy : 0 ≤ y) : 7 * (1 - Real.exp (-(101/5000) * y)) ≤ Real.sqrt y := by
  set u := Real.sqrt y with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hyu : y = u ^ 2 := (Real.sq_sqrt hy).symm
  have he : 0 < Real.exp (-(101/5000) * y) := Real.exp_pos _
  by_cases h7 : 7 ≤ u
  · nlinarith
  · push Not at h7
    have h1 : 1 - Real.exp (-(101/5000) * y) ≤ (101/5000) * y := by
      have := Real.add_one_le_exp (-(101/5000) * y); linarith
    rw [hyu] at h1 ⊢
    have h2 : 7 * ((101/5000) * u ^ 2) ≤ u := by nlinarith [mul_le_mul_of_nonneg_left h7.le hu0]
    linarith

lemma sqrt_hi (y : ℝ) (hy : 0 ≤ y) : Real.sqrt y ≤ Real.exp (1/4 * y) := by
  have h1 : Real.sqrt y ≤ 1 + 1/4 * y := by
    have hyu : y = Real.sqrt y ^ 2 := (Real.sq_sqrt hy).symm
    nlinarith [sq_nonneg (Real.sqrt y - 2)]
  have := Real.add_one_le_exp (1/4 * y)
  linarith

end H357

open H357 OMA.S_mo_357089 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357089.main) := by
  intro H
  have HH := H 50 500 2 (10^16) (by norm_num) (by norm_num) (by norm_num)
  have : IsProbabilityMeasure (stdGauss 50) := by unfold stdGauss; infer_instance
  have hmeas : ∀ p : ℝ, Measurable (fun x : Fin 50 → ℝ => OMA.S_mo_357089.lpNorm p x) := by
    intro p; unfold OMA.S_mo_357089.lpNorm; fun_prop
  -- sums of squares
  set S : (Fin 50 → ℝ) → ℝ := fun x => ∑ i, x i ^ 2 with hS
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _)
  -- integrability of OMA.S_mo_357089.lpNorm 2
  have hI2 : Integrable (fun x => OMA.S_mo_357089.lpNorm 2 x) (stdGauss 50) := by
    refine Integrable.mono' (piG 50 (1/4) (by norm_num)).1 (hmeas 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (lp_nonneg _ _), lp2]
    exact sqrt_hi _ (hS0 x)
  -- upper bound of m2
  have hm2hi : ∫ x, OMA.S_mo_357089.lpNorm 2 x ∂(stdGauss 50) ≤ 2 ^ 50 := by
    calc ∫ x, OMA.S_mo_357089.lpNorm 2 x ∂(stdGauss 50) ≤ ∫ x, Real.exp (1/4 * S x) ∂(stdGauss 50) := by
          apply integral_mono hI2 (piG 50 (1/4) (by norm_num)).1
          intro x; simp only [lp2]; exact sqrt_hi _ (hS0 x)
      _ = G (1/4) ^ 50 := (piG 50 (1/4) (by norm_num)).2
      _ ≤ 2 ^ 50 := by
          apply pow_le_pow_left₀ (by unfold G; positivity)
          unfold G
          rw [div_le_iff₀ (by positivity)]
          have : (1/2 : ℝ) ≤ Real.sqrt (1 - 2 * (1/4)) := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          linarith
  -- lower bound of m2
  have hm2lo : 439/100 ≤ ∫ x, OMA.S_mo_357089.lpNorm 2 x ∂(stdGauss 50) := by
    have hint := (piG 50 (-(101/5000)) (by norm_num))
    calc (439/100 : ℝ) ≤ 7 * (1 - G (-(101/5000)) ^ 50) := by
          have : G (-(101/5000)) = 50/51 := by
            unfold G
            rw [show (1 - 2 * (-(101/5000)) : ℝ) = (51/50) ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
            norm_num
          rw [this]; norm_num
      _ = ∫ x, 7 * (1 - Real.exp (-(101/5000) * S x)) ∂(stdGauss 50) := by
          rw [integral_const_mul, integral_sub (integrable_const _) hint.1, hint.2]
          simp
      _ ≤ _ := by
          apply integral_mono (((integrable_const (1:ℝ)).sub hint.1).const_mul 7) hI2
          intro x; simp only [lp2]; exact sqrt_lo _ (hS0 x)
  -- upper bound of mp
  have hmp : ∫ x, OMA.S_mo_357089.lpNorm 500 x ∂(stdGauss 50) ≤ 39/10 := by
    set W : (Fin 50 → ℝ) → ℝ := fun x => ∑ j, Real.exp (3/8 * x j ^ 2) with hW
    have hWi : Integrable W (stdGauss 50) :=
      integrable_finsetSum _ (fun j _ => (coordInt 50 j _ (intG_integrable (3/8) (by norm_num))).1)
    have hWint : ∫ x, W x ∂(stdGauss 50) = 100 := by
      rw [hW, integral_finsetSum _ (fun j _ => (coordInt 50 j _ (intG_integrable (3/8) (by norm_num))).1)]
      simp_rw [fun j => (coordInt 50 j _ (intG_integrable (3/8) (by norm_num))).2, intG _ (by norm_num : (3/8:ℝ) < 1/2)]
      unfold G
      rw [show (1 - 2 * (3/8) : ℝ) = (1/2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have he5 : 148 ≤ Real.exp 5 := by
      have := Real.exp_one_gt_d9
      rw [show (5:ℝ) = ((5:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (148:ℝ) ≤ 2.7182818283 ^ 5 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) this.le 5
    calc ∫ x, OMA.S_mo_357089.lpNorm 500 x ∂(stdGauss 50)
        ≤ ∫ x, (11/10) * (((W x / Real.exp 5 + 4) / (21/16) + 7/2) / 2) ∂(stdGauss 50) := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => lp_nonneg _ _))
          · exact ((((hWi.div_const _).add (integrable_const _)).div_const _).add
              (integrable_const _)).div_const _ |>.const_mul _
          · refine Filter.Eventually.of_forall (fun x => ?_)
            apply lp500_le x _ _ (fun i => coord_R x i)
            have := coord_R x 0
            linarith [abs_nonneg (x 0)]
      _ = ∫ x, ((11/10) / 2 / (21/16) / Real.exp 5) * W x
            + (11/10) * ((4 / (21/16) + 7/2) / 2) ∂(stdGauss 50) := by
          congr 1; funext x; ring
      _ = (11/10) * (((100 / Real.exp 5 + 4) / (21/16) + 7/2) / 2) := by
          rw [integral_add (hWi.const_mul _) (integrable_const _), integral_const_mul, hWint,
            integral_const]
          simp
          ring
      _ ≤ 39/10 := by
          have : 100 / Real.exp 5 ≤ 100 / 148 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) he5
          nlinarith
  have hexp : ∀ m : ℕ, (2.7182818283:ℝ) ^ m ≤ Real.exp m := by
    intro m
    rw [show (m:ℝ) = (m:ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le m
  set t : ℝ := 10 ^ 16 with ht
  set k : ℝ := 2 * 10 ^ 8 with hk
  set lam : ℝ := 1/2 - 1 / (2 * k ^ 2) with hlam
  have hlam1 : lam < 1/2 := by rw [hlam]; have : 0 < 1 / (2 * k ^ 2) := by positivity
                               linarith
  have hlam0 : 0 < lam := by rw [hlam, hk]; norm_num
  have hG : G lam = k := by
    unfold G
    rw [show 1 - 2 * lam = (1 / k) ^ 2 by rw [hlam]; field_simp; ring,
      Real.sqrt_sq (by positivity)]
    field_simp
  -- lower bound on the p tail
  have hlow : (1/10) * (1/3) * Real.exp (-(t + 39/10 + 1/10) ^ 2 / 2) ≤ tailDev 50 500 t := by
    calc _ ≤ (gaussianReal 0 1).real (Set.Ioc (t + 39/10) (t + 39/10 + 1/10)) :=
          lowTail _ _ (by positivity) (by norm_num)
      _ = (stdGauss 50).real {x | x 0 ∈ Set.Ioc (t + 39/10) (t + 39/10 + 1/10)} :=
          (coordMeas 50 0 _ measurableSet_Ioc).symm
      _ ≤ tailDev 50 500 t := by
          unfold tailDev
          refine measureReal_mono ?_ (measure_ne_top _ _)
          intro x hx
          simp only [Set.mem_setOf_eq, Set.mem_Ioc] at hx ⊢
          have h1 := coord_le x 0
          have h2 := le_abs_self (x 0)
          rw [lt_abs]; left; linarith
  -- upper bound on the q tail
  have hhigh : tailDev 50 2 t ≤ k ^ 50 * Real.exp (-(lam * (t + 439/100) ^ 2)) := by
    have hpi := piG 50 lam hlam1
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (fun x => (Real.exp_pos (lam * S x)).le)) hpi.1
      (Real.exp (lam * (t + 439/100) ^ 2))
    rw [hpi.2, hG] at hmk
    have hsub : tailDev 50 2 t ≤
        (stdGauss 50).real {x | Real.exp (lam * (t + 439/100) ^ 2) ≤ Real.exp (lam * S x)} := by
      unfold tailDev
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      have h0 := lp_nonneg 2 x
      have hpos : t + 439/100 < OMA.S_mo_357089.lpNorm 2 x := by
        rcases lt_abs.mp hx with h | h
        · linarith
        · have : (2:ℝ) ^ 50 < t := by rw [ht]; norm_num
          linarith
      rw [lp2] at hpos
      have hsq : (t + 439/100) ^ 2 ≤ S x := by
        have := Real.sq_sqrt (hS0 x)
        nlinarith [Real.sqrt_nonneg (S x)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hlam0.le)
    have hE := Real.exp_pos (lam * (t + 439/100) ^ 2)
    rw [Real.exp_neg]
    calc tailDev 50 2 t ≤ _ := hsub
      _ ≤ k ^ 50 / Real.exp (lam * (t + 439/100) ^ 2) := by
          rw [le_div_iff₀ hE]; linarith
      _ = _ := by rw [div_eq_mul_inv]
  have hk20 : k ≤ Real.exp 20 := by
    have := hexp 20; push_cast at this; rw [hk]; linarith [show (2 * 10 ^ 8 : ℝ) ≤ 2.7182818283 ^ 20 by norm_num]
  have he4 : 30 ≤ Real.exp 4 := by
    have := hexp 4; push_cast at this; linarith [show (30 : ℝ) ≤ 2.7182818283 ^ 4 by norm_num]
  have hk50 : k ^ 50 ≤ Real.exp 1000 := by
    calc k ^ 50 ≤ Real.exp 20 ^ 50 := pow_le_pow_left₀ (by positivity) hk20 50
      _ = Real.exp 1000 := by rw [← Real.exp_nat_mul]; norm_num
  have hfin : Real.exp 4 * Real.exp 1000 * Real.exp (-(lam * (t + 439/100) ^ 2))
      < Real.exp (-(t + 39/10 + 1/10) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp, hlam, hk, ht]
    norm_num
  have := HH
  have e1 := Real.exp_pos (-(t + 39/10 + 1/10) ^ 2 / 2)
  have e2 := Real.exp_pos (-(lam * (t + 439/100) ^ 2))
  have : (1/30) * Real.exp (-(t + 39/10 + 1/10) ^ 2 / 2) ≤ Real.exp 1000 * Real.exp (-(lam * (t + 439/100) ^ 2)) := by
    calc _ = (1/10) * (1/3) * Real.exp (-(t + 39/10 + 1/10) ^ 2 / 2) := by ring
      _ ≤ _ := hlow.trans (HH.trans hhigh)
      _ ≤ _ := mul_le_mul_of_nonneg_right hk50 e2.le
  nlinarith [Real.exp_pos 1000]

