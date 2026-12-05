import OMAStatements.S_mo_85150
import Mathlib

namespace OMA.P_mo_85150

open Filter Topology Real

lemma pow_exp_le (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr : 0 ≤ r) :
    r ^ m * exp (-r) ≤ (m : ℝ) ^ m * exp (-(m : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : r / m ≤ exp (r / m - 1) := by linarith [add_one_le_exp (r / m - 1)]
  have h2 : (r / m) ^ m ≤ exp (r - m) := by
    calc (r / m) ^ m ≤ exp (r / m - 1) ^ m :=
          pow_le_pow_left₀ (div_nonneg hr hm'.le) h1 m
      _ = exp (r - m) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h3 : r ^ m ≤ (m : ℝ) ^ m * exp (r - m) := by
    rw [div_pow] at h2
    rwa [div_le_iff₀ (pow_pos hm' m), mul_comm] at h2
  calc r ^ m * exp (-r) ≤ (m : ℝ) ^ m * exp (r - m) * exp (-r) :=
        mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    _ = (m : ℝ) ^ m * exp (-(m : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma stirling_bound (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ m * exp (-(m : ℝ)) / (m.factorial : ℝ) ≤ 1 / √(m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs := Stirling.sqrt_pi_le_stirlingSeq (n := m) (by omega)
  unfold Stirling.stirlingSeq at hs
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have he : ((m : ℝ) / exp 1) ^ m = (m : ℝ) ^ m * exp (-(m : ℝ)) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg, div_eq_mul_inv]
  rw [he] at hs
  have hA : 0 < (m : ℝ) ^ m * exp (-(m : ℝ)) := by positivity
  have hsq : 0 < √(2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ (mul_pos hsq hA)] at hs
  have hpi : 1 ≤ √π := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  have hmono : √(m : ℝ) ≤ √(2 * (m : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm'
  rw [div_le_div_iff₀ hf hsm, one_mul]
  calc (m : ℝ) ^ m * exp (-(m : ℝ)) * √(m : ℝ)
      ≤ (m : ℝ) ^ m * exp (-(m : ℝ)) * √(2 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hmono hA.le
    _ ≤ √π * (√(2 * (m : ℝ)) * ((m : ℝ) ^ m * exp (-(m : ℝ)))) := by
        nlinarith [mul_pos hsq hA]
    _ ≤ m.factorial := hs

lemma term_bound (k : ℕ) (x : ℝ) :
    exp (-x ^ 2) * (x ^ (2 ^ (k + 1)) / ((2 ^ k).factorial : ℝ)) ≤ (√2)⁻¹ ^ k := by
  have hm : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h1 := pow_exp_le (2 ^ k) hm (x ^ 2) (sq_nonneg x)
  have h2 := stirling_bound (2 ^ k) hm
  have hf : (0 : ℝ) < (2 ^ k).factorial := by exact_mod_cast Nat.factorial_pos _
  have heq : exp (-x ^ 2) * (x ^ (2 ^ (k + 1)) / ((2 ^ k).factorial : ℝ)) =
      (x ^ 2) ^ (2 ^ k) * exp (-(x ^ 2)) / ((2 ^ k).factorial : ℝ) := by
    rw [← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by ring]; ring
  have hsq : (1 : ℝ) / √(((2 ^ k : ℕ) : ℝ)) = (√2)⁻¹ ^ k := by
    rw [inv_pow, one_div]; congr 1; push_cast
    rw [show (2 : ℝ) ^ k = (√2 ^ k) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]]
    exact Real.sqrt_sq (by positivity)
  rw [heq, ← hsq]
  calc (x ^ 2) ^ (2 ^ k) * exp (-(x ^ 2)) / ((2 ^ k).factorial : ℝ)
      ≤ (((2 ^ k : ℕ) : ℝ)) ^ (2 ^ k) * exp (-(((2 ^ k : ℕ) : ℝ))) / ((2 ^ k).factorial : ℝ) :=
        div_le_div_of_nonneg_right h1 hf.le
    _ ≤ _ := h2

lemma term_tendsto (k : ℕ) :
    Tendsto (fun x : ℝ => exp (-x ^ 2) * (x ^ (2 ^ (k + 1)) / ((2 ^ k).factorial : ℝ)))
      atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 ^ k)).comp
    (tendsto_pow_atTop (two_ne_zero (α := ℕ)))).div_const ((2 ^ k).factorial : ℝ)
  rw [zero_div] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply]
  rw [← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by ring]; ring

lemma real_tendsto :
    Tendsto (fun x : ℝ => exp (-x ^ 2) *
        ∑' k : ℕ, x ^ (2 ^ (k + 1)) / ((2 ^ k).factorial : ℝ)) atTop (𝓝 0) := by
  have hfun : (fun x : ℝ => exp (-x ^ 2) *
        ∑' k : ℕ, x ^ (2 ^ (k + 1)) / ((2 ^ k).factorial : ℝ)) =
      fun x : ℝ => ∑' k : ℕ, exp (-x ^ 2) * (x ^ (2 ^ (k + 1)) / ((2 ^ k).factorial : ℝ)) := by
    funext x; rw [tsum_mul_left]
  rw [hfun]
  have hs : Summable (fun k : ℕ => (√2)⁻¹ ^ k) := by
    apply summable_geometric_of_lt_one (by positivity)
    rw [inv_lt_one₀ (by positivity)]
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ : ℕ => (0 : ℝ))
    hs term_tendsto ?_
  · simpa using h
  · refine Eventually.of_forall fun x k => ?_
    rw [Real.norm_of_nonneg]
    · exact term_bound k x
    · have : 0 ≤ x ^ (2 ^ (k + 1)) := by
        rw [pow_succ, pow_mul]; positivity
      positivity

end OMA.P_mo_85150

theorem OMA.solution : type_of% @OMA.S_mo_85150.main := by
  exact OMA.P_mo_85150.real_tendsto.comp Filter.tendsto_comap
