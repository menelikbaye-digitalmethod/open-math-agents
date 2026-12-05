import OMAStatements.S_oeis_a047788
import Mathlib

open Finset Filter Topology PowerSeries

namespace GLN

open OMA.S_oeis_a047788 (chi3)
abbrev sq := OMA.S_oeis_a047788.seq


/-! ### the recurrence -/

lemma seq_len (n : ℕ) : (sq n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold sq OMA.S_oeis_a047788.seq; rw [List.length_append, ih]; rfl

noncomputable def u (n : ℕ) : ℚ := (sq n).getD n 0

lemma seq_getD (n k : ℕ) (h : k ≤ n) : (sq n).getD k 0 = u k := by
  induction n with
  | zero => obtain rfl : k = 0 := by omega
            rfl
  | succ n ih =>
    rcases Nat.lt_or_ge n k with h1 | h1
    · obtain rfl : k = n + 1 := by omega
      rfl
    · rw [← ih h1]
      conv_lhs => unfold sq OMA.S_oeis_a047788.seq
      rw [List.getD_append _ _ _ _ (by rw [seq_len]; omega)]

lemma u_zero : u 0 = 1 / 2 := rfl
lemma u_succ (n : ℕ) : u (n + 1) = -(1 / 3) * ∑ j ∈ range (n + 1), (2 / ((2 * (j + 1)).factorial : ℚ)) * u (n - j) := by
  have h : u (n + 1) = -(1 / 3) * ∑ j ∈ range (n + 1), (2 / ((2 * (j + 1)).factorial : ℚ)) * (sq n).getD (n - j) 0 := by
    unfold u
    conv_lhs => unfold sq OMA.S_oeis_a047788.seq
    rw [List.getD_append_right _ _ _ _ (by rw [seq_len]), seq_len, Nat.sub_self]; rfl
  rw [h]
  congr 1
  exact sum_congr rfl fun j _ => by rw [seq_getD n (n - j) (by omega)]

/-! ### Bernoulli polynomials at 1/3 -/

noncomputable def be (n : ℕ) : ℚ := (Polynomial.bernoulli n).eval (1 / 3) / n.factorial
noncomputable def F : PowerSeries ℚ := PowerSeries.mk be
noncomputable def E : PowerSeries ℚ := rescale (1 / 3 : ℚ) (exp ℚ)
noncomputable def En : PowerSeries ℚ := rescale (-(1 / 3) : ℚ) (exp ℚ)

lemma EEn : E * En = 1 := by
  unfold E En
  rw [exp_mul_exp_eq_exp_add]
  norm_num
lemma E3 : E ^ 3 = exp ℚ := by
  have h2 : E ^ 2 = rescale (2 / 3 : ℚ) (exp ℚ) := by
    rw [pow_two]; unfold E; rw [exp_mul_exp_eq_exp_add]; norm_num
  rw [pow_succ, h2]; unfold E; rw [exp_mul_exp_eq_exp_add]; norm_num

lemma gen : F * (E ^ 3 - 1) = X * E := by
  have h := Polynomial.bernoulli_generating_function (A := ℚ) (1 / 3)
  rw [E3]
  unfold E
  rw [← h]
  congr 1
  unfold F be
  ext n
  rw [coeff_mk, coeff_mk]
  simp [div_eq_inv_mul]

noncomputable def Fn : PowerSeries ℚ := rescale (-1 : ℚ) F

lemma resc_E : rescale (-1 : ℚ) E = En := by
  unfold E En; rw [rescale_rescale]; norm_num

lemma gen' : Fn * (E ^ 3 - 1) = X * E ^ 2 := by
  have h := congrArg (rescale (-1 : ℚ)) gen
  rw [map_mul, map_sub, map_pow, map_one, map_mul, resc_E] at h
  have hX : rescale (-1 : ℚ) X = -X := by
    ext n; rw [coeff_rescale, coeff_X, map_neg, coeff_X]; split_ifs with h1
    · subst h1; norm_num
    · simp
  rw [hX] at h
  change Fn * (En ^ 3 - 1) = -X * En at h
  have e := EEn
  have e3 : E ^ 3 * En ^ 3 = 1 := by rw [← mul_pow, e, one_pow]
  linear_combination (-E ^ 3) * h + Fn * e3 + X * E ^ 2 * e

lemma main_id : (F - Fn) * (E + 1 + En) = -X := by
  have h1 := gen
  have h2 := gen'
  have e := EEn
  have hne : E - 1 ≠ 0 := by
    intro h0
    have := congrArg (coeff 1) h0
    unfold E at this
    rw [map_sub, coeff_rescale, coeff_exp, coeff_one] at this
    norm_num at this
  have h3 : (E - 1) * ((F - Fn) * (E ^ 2 + E + 1) + X * E) = 0 := by linear_combination h1 - h2
  have h4 := (mul_eq_zero.1 h3).resolve_left hne
  linear_combination En * h4 - ((F - Fn) * (E + 1) + X) * e

lemma D_coeff (n : ℕ) : coeff n (F - Fn) = if n % 2 = 1 then 2 * be n else 0 := by
  unfold Fn F
  rw [map_sub, coeff_rescale, coeff_mk]
  split_ifs with h
  · rw [Odd.neg_one_pow (Nat.odd_iff.2 h)]; ring
  · rw [Even.neg_one_pow (Nat.even_iff.2 (by omega))]; ring

lemma H_coeff (n : ℕ) : coeff n (E + (1 : PowerSeries ℚ) + En) = if n = 0 then (3:ℚ) else if n % 2 = 0 then 2 / ((3:ℚ) ^ n * (n.factorial : ℚ)) else 0 := by
  unfold E En
  rw [map_add, map_add, coeff_rescale, coeff_rescale, coeff_exp, coeff_one]
  by_cases h0 : n = 0
  · subst h0; norm_num
  · rw [if_neg h0, if_neg h0]
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    split_ifs with h
    · rw [Even.neg_pow (Nat.even_iff.2 h)]; simp; field_simp; norm_num
    · rw [Odd.neg_pow (Nat.odd_iff.2 (by omega))]; simp

lemma be_rec (n : ℕ) : ∑ j ∈ range (n + 1), coeff (2 * j) (E + (1 : PowerSeries ℚ) + En) * (2 * be (2 * (n - j) + 1)) = if n = 0 then (-1:ℚ) else 0 := by
  have h := congrArg (coeff (2 * n + 1)) main_id
  rw [mul_comm (F - Fn), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (E + (1 : PowerSeries ℚ) + En) * coeff j (F - Fn)), map_neg, coeff_X] at h
  have hr : -(if 2 * n + 1 = 1 then (1:ℚ) else 0) = if n = 0 then (-1:ℚ) else 0 := by
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [if_neg (by omega), if_neg h0, neg_zero]
  rw [hr] at h
  rw [← h]
  symm
  rw [← sum_subset (s₁ := (range (n + 1)).image (fun j => 2 * j)) (s₂ := range (2 * n + 1).succ)]
  · rw [sum_image (by intro a _ b _ hab; simp only at hab; omega)]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [D_coeff, if_pos (by omega), show 2 * n + 1 - 2 * j = 2 * (n - j) + 1 by omega]
  · intro i hi
    rw [mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    rw [mem_range] at hj ⊢; omega
  · intro i hi hni
    rw [mem_range] at hi
    have hodd : i % 2 = 1 := by
      by_contra hc
      apply hni
      rw [mem_image]
      exact ⟨i / 2, mem_range.2 (by omega), by omega⟩
    rw [H_coeff, if_neg (by omega), if_neg (by omega), zero_mul]

theorem be_u (n : ℕ) : be (2 * n + 1) = -u n / 3 ^ (2 * n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := be_rec n
    rw [sum_range_succ', mul_zero, H_coeff, if_pos rfl, Nat.sub_zero] at h
    rcases n with _ | n
    · simp at h
      rw [u_zero]; norm_num; linarith
    · rw [if_neg (by omega)] at h
      have h2 : ∑ j ∈ range (n + 1), coeff (2 * (j + 1)) (E + (1 : PowerSeries ℚ) + En) * (2 * be (2 * (n + 1 - (j + 1)) + 1)) = -(2 / 3 ^ (2 * n + 3)) * ∑ j ∈ range (n + 1), (2 / ((2 * (j + 1)).factorial : ℚ)) * u (n - j) := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [H_coeff, if_neg (by omega), if_pos (by omega), show n + 1 - (j + 1) = n - j by omega, ih (n - j) (by omega)]
        have hp : (3:ℚ) ^ (2 * n + 3) = 3 ^ (2 * (j + 1)) * 3 ^ (2 * (n - j) + 1) := by rw [← pow_add]; congr 1; omega
        rw [hp]
        have : ((2 * (j + 1)).factorial : ℚ) ≠ 0 := by positivity
        field_simp
      rw [h2] at h
      have h3 := u_succ n
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring] at h ⊢
      have hp : (3:ℚ) ^ (2 * n + 3) ≠ 0 := by positivity
      rw [eq_div_iff hp]
      have h4 : ∑ j ∈ range (n + 1), (2 / ((2 * (j + 1)).factorial : ℚ)) * u (n - j) = -3 * u (n + 1) := by rw [h3]; ring
      rw [h4] at h
      field_simp at h
      linarith

/-! ### the L-values -/

lemma chi_sin (k : ℕ) : Real.sin (2 * Real.pi * k * (1 / 3)) = Real.sqrt 3 / 2 * chi3 k := by
  have hk := Nat.div_add_mod k 3
  have e : 2 * Real.pi * k * (1 / 3) = 2 * Real.pi * ((k % 3 : ℕ) : ℝ) / 3 + ((k / 3 : ℕ) : ℝ) * (2 * Real.pi) := by
    have : (k:ℝ) = 3 * ((k / 3 : ℕ) : ℝ) + ((k % 3 : ℕ) : ℝ) := by exact_mod_cast hk.symm
    rw [this]; ring
  rw [e, Real.sin_add_nat_mul_two_pi]
  unfold chi3
  have hlt := Nat.mod_lt k (by norm_num : 3 > 0)
  interval_cases h : k % 3
  · simp
  · have : 2 * Real.pi * ((1:ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 := by push_cast; ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]; simp
  · have : 2 * Real.pi * ((2:ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi := by push_cast; ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_three]; simp

lemma case_pos (n : ℕ) (hn : n ≠ 0) : HasSum (fun k : ℕ => chi3 (k + 1) / ((k + 1 : ℝ) ^ (2 * n + 1))) (2 / Real.sqrt 3 * ((-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n + 1) / 2 * ((be (2 * n + 1) : ℚ) : ℝ))) := by
  have h := hasSum_one_div_nat_pow_mul_sin hn (x := 1 / 3) ⟨by norm_num, by norm_num⟩
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h2 := (hasSum_nat_add_iff' 1).2 (h.mul_left (2 / Real.sqrt 3))
  simp only [sum_range_one] at h2
  rw [Nat.cast_zero, zero_pow (by omega)] at h2
  norm_num at h2
  have hv : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n + 1))).eval (1 / 3) = (((Polynomial.bernoulli (2 * n + 1)).eval (1 / 3) : ℚ) : ℝ) := by
    have : (1 / 3 : ℝ) = algebraMap ℚ ℝ (1 / 3) := by simp
    rw [this, Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
    simp
  have h4 := h.mul_left (2 / Real.sqrt 3)
  have h5 := (hasSum_nat_add_iff' 1).2 h4
  rw [sum_range_one] at h5
  have hz : 2 / Real.sqrt 3 * (1 / ((0:ℕ) : ℝ) ^ (2 * n + 1) * Real.sin (2 * Real.pi * ((0:ℕ) : ℝ) * (1 / 3))) = 0 := by simp
  rw [hz, sub_zero, hv] at h5
  have hval : 2 / Real.sqrt 3 * ((-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n + 1) / 2 / ((2 * n + 1).factorial : ℝ) * (((Polynomial.bernoulli (2 * n + 1)).eval (1 / 3) : ℚ) : ℝ)) = 2 / Real.sqrt 3 * ((-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n + 1) / 2 * ((be (2 * n + 1) : ℚ) : ℝ)) := by
    unfold be; push_cast; ring
  rw [hval] at h5
  refine h5.congr_fun fun k => ?_
  rw [chi_sin]
  push_cast
  field_simp

lemma int_val : ∫ t in (0:ℝ)..1, (1 + t + t ^ 2)⁻¹ = Real.pi / (3 * Real.sqrt 3) := by
  have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
  have h32 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => 2 / Real.sqrt 3 * Real.arctan ((2 * t + 1) / Real.sqrt 3)) ((1 + t + t ^ 2)⁻¹) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (2 * t + 1) / Real.sqrt 3) (2 / Real.sqrt 3) t := by
      have := (((hasDerivAt_id t).const_mul 2).add_const 1).div_const (Real.sqrt 3)
      simpa using this
    have h2 := (h1.arctan).const_mul (2 / Real.sqrt 3)
    refine h2.congr_deriv ?_
    have hp : 0 < 1 + t + t ^ 2 := by nlinarith [sq_nonneg (t + 1/2)]
    have hq : 1 + ((2 * t + 1) / Real.sqrt 3) ^ 2 = 4 / 3 * (1 + t + t ^ 2) := by rw [div_pow, h32]; ring
    rw [hq]
    field_simp
    rw [h32]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun t _ => by nlinarith [sq_nonneg (t + 1/2)]))]
  have e1 : (2 * (1:ℝ) + 1) / Real.sqrt 3 = Real.sqrt 3 := by rw [div_eq_iff h3.ne', ← pow_two, h32]; norm_num
  have e0 : (2 * (0:ℝ) + 1) / Real.sqrt 3 = (Real.sqrt 3)⁻¹ := by rw [mul_zero, zero_add, one_div]
  rw [e1, e0, Real.arctan_sqrt_three, Real.arctan_inv_sqrt_three]
  field_simp; norm_num

lemma sum3 (M : ℕ) : ∑ k ∈ range (3 * M), chi3 (k + 1) / ((k + 1 : ℝ)) = ∫ t in (0:ℝ)..1, (1 - t ^ (3 * M)) * (1 + t + t ^ 2)⁻¹ := by
  have hp : ∀ t : ℝ, 1 + t + t ^ 2 ≠ 0 := fun t => by nlinarith [sq_nonneg (t + 1/2)]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    have c1 : chi3 (3 * M + 1) = 1 := by unfold chi3; rw [if_pos (by omega)]
    have c2 : chi3 (3 * M + 1 + 1) = -1 := by unfold chi3; rw [if_neg (by omega), if_pos (by omega)]
    have c3 : chi3 (3 * M + 1 + 1 + 1) = 0 := by unfold chi3; rw [if_neg (by omega), if_neg (by omega)]
    rw [c1, c2, c3]
    have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable (fun t => f t * (1 + t + t ^ 2)⁻¹) MeasureTheory.volume 0 1 := fun f hf =>
      (hf.mul (Continuous.inv₀ (by fun_prop) hp)).intervalIntegrable _ _
    have hd : ∫ t in (0:ℝ)..1, ((1 - t ^ (3 * M + 1 + 1 + 1)) * (1 + t + t ^ 2)⁻¹ - (1 - t ^ (3 * M)) * (1 + t + t ^ 2)⁻¹) = 1 / (3 * M + 1) - 1 / (3 * M + 2) := by
      have e : ∀ t : ℝ, (1 - t ^ (3 * M + 1 + 1 + 1)) * (1 + t + t ^ 2)⁻¹ - (1 - t ^ (3 * M)) * (1 + t + t ^ 2)⁻¹ = t ^ (3 * M) - t ^ (3 * M + 1) := by
        intro t
        rw [← sub_mul, mul_inv_eq_iff_eq_mul₀ (hp t)]; ring
      simp_rw [e]
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, integral_pow]
      push_cast; norm_num; ring
    rw [intervalIntegral.integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop))] at hd
    push_cast
    have : ∫ t in (0:ℝ)..1, (1 - t ^ (3 * M + 1 + 1 + 1)) * (1 + t + t ^ 2)⁻¹ = (∫ t in (0:ℝ)..1, (1 - t ^ (3 * M)) * (1 + t + t ^ 2)⁻¹) + (1 / (3 * M + 1) - 1 / (3 * M + 2)) := by linarith
    rw [this]; ring

lemma case_zero : Tendsto (fun N : ℕ => ∑ k ∈ range N, chi3 (k + 1) / ((k + 1 : ℝ))) atTop (𝓝 (Real.pi / (3 * Real.sqrt 3))) := by
  have hp : ∀ t : ℝ, 1 + t + t ^ 2 ≠ 0 := fun t => by nlinarith [sq_nonneg (t + 1/2)]
  have hchi : ∀ k, |chi3 k| ≤ 1 := fun k => by unfold chi3; split_ifs <;> simp
  have hb : ∀ M : ℕ, |∑ k ∈ range (3 * M), chi3 (k + 1) / ((k + 1 : ℝ)) - Real.pi / (3 * Real.sqrt 3)| ≤ 1 / (3 * M + 1) := by
    intro M
    have c1 : Continuous fun t : ℝ => (1 + t + t ^ 2)⁻¹ := Continuous.inv₀ (by fun_prop) hp
    have c2 : Continuous fun t : ℝ => (1 - t ^ (3 * M)) * (1 + t + t ^ 2)⁻¹ := Continuous.mul (by fun_prop) c1
    rw [sum3, ← int_val, ← intervalIntegral.integral_sub (c2.intervalIntegrable 0 1) (c1.intervalIntegrable 0 1)]
    have hI : ∫ t in (0:ℝ)..1, t ^ (3 * M) = 1 / (3 * M + 1) := by rw [integral_pow]; push_cast; simp
    rw [← hI, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine Eventually.of_forall fun t ht => ?_
    have e : (1 - t ^ (3 * M)) * (1 + t + t ^ 2)⁻¹ - (1 + t + t ^ 2)⁻¹ = -(t ^ (3 * M) * (1 + t + t ^ 2)⁻¹) := by ring
    rw [e, norm_neg, norm_mul, Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
    refine mul_le_of_le_one_right (pow_nonneg ht.1.le _) ?_
    have h1 : 1 ≤ 1 + t + t ^ 2 := by have := ht.1; nlinarith
    rw [norm_inv, Real.norm_of_nonneg (by linarith)]
    exact inv_le_one_of_one_le₀ h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M0, hM0⟩ := exists_nat_gt (3 / ε)
  refine ⟨3 * M0 + 3, fun N hN => ?_⟩
  set M := N / 3 with hM
  have hNM := Nat.div_add_mod N 3
  rw [← hM] at hNM
  have hlt := Nat.mod_lt N (by norm_num : 3 > 0)
  have hMM : M0 < M := by omega
  have hMr : 3 / ε < M := hM0.trans (by exact_mod_cast hMM)
  have hM0' : (0:ℝ) < M := lt_trans (by positivity) hMr
  have hdiff : |∑ k ∈ range N, chi3 (k + 1) / ((k + 1 : ℝ)) - ∑ k ∈ range (3 * M), chi3 (k + 1) / ((k + 1 : ℝ))| ≤ 2 / (3 * M + 1) := by
    rw [← sum_range_add_sum_Ico _ (show 3 * M ≤ N by omega), add_sub_cancel_left]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ Ico (3 * M) N, 1 / (3 * (M:ℝ) + 1) := by
          refine sum_le_sum fun k hk => ?_
          rw [mem_Ico] at hk
          rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (k:ℝ) + 1)]
          have h1 : 3 * (M:ℝ) ≤ k := by exact_mod_cast hk.1
          exact div_le_div₀ (by norm_num) (hchi _) (by positivity) (by linarith)
      _ = ((N - 3 * M : ℕ) : ℝ) * (1 / (3 * (M:ℝ) + 1)) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ 2 * (1 / (3 * (M:ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by omega : N - 3 * M ≤ 2)
      _ = _ := by ring
  rw [Real.dist_eq]
  have hbM := hb M
  have htri := abs_add_le (∑ k ∈ range N, chi3 (k + 1) / ((k + 1 : ℝ)) - ∑ k ∈ range (3 * M), chi3 (k + 1) / ((k + 1 : ℝ))) (∑ k ∈ range (3 * M), chi3 (k + 1) / ((k + 1 : ℝ)) - Real.pi / (3 * Real.sqrt 3))
  rw [sub_add_sub_cancel] at htri
  have hfin : 2 / (3 * (M:ℝ) + 1) + 1 / (3 * M + 1) < ε := by
    rw [← add_div, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hMr
    nlinarith
  linarith

end GLN

open GLN Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a047788.main := by
  intro n
  have hI : ((OMA.S_oeis_a047788.a n : ℝ) / (OMA.S_oeis_a047788.b n : ℝ)) = (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) * ((u n : ℚ) : ℝ) := by
    unfold OMA.S_oeis_a047788.a OMA.S_oeis_a047788.b
    have h : ((OMA.S_oeis_a047788.I n : ℚ) : ℝ) = ((OMA.S_oeis_a047788.I n).num : ℝ) / ((OMA.S_oeis_a047788.I n).den : ℝ) := by
      exact_mod_cast (Rat.cast_def (K := ℝ) (OMA.S_oeis_a047788.I n))
    rw [← h]
    unfold OMA.S_oeis_a047788.I u
    push_cast; rfl
  rw [hI]
  have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
  have hpow : (3:ℝ) ^ ((2 * n : ℝ) + 3 / 2) = 3 ^ (2 * n + 1) * Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  rw [hpow]
  by_cases hn : n = 0
  · subst hn
    have h := case_zero
    have e : (-1 : ℝ) ^ 0 * ((2 * 0).factorial : ℝ) * ((u 0 : ℚ) : ℝ) * (2 * Real.pi) ^ (2 * 0 + 1) / (((2 * 0).factorial : ℝ) * (3 ^ (2 * 0 + 1) * Real.sqrt 3)) = Real.pi / (3 * Real.sqrt 3) := by
      rw [u_zero]; norm_num; ring
    rw [e]
    refine h.congr fun N => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    norm_num
  · have h := (case_pos n hn).tendsto_sum_nat
    rw [be_u] at h
    have hf : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
    have e : 2 / Real.sqrt 3 * ((-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n + 1) / 2 * ((-u n / 3 ^ (2 * n + 1) : ℚ) : ℝ)) = (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) * ((u n : ℚ) : ℝ) * (2 * Real.pi) ^ (2 * n + 1) / (((2 * n).factorial : ℝ) * (3 ^ (2 * n + 1) * Real.sqrt 3)) := by
      push_cast
      rw [pow_succ (-1:ℝ) n]
      field_simp
    rw [e] at h
    exact h
