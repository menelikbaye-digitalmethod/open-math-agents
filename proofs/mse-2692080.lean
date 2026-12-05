import OMAStatements.S_mse_2692080

namespace OMA.P_mse_2692080

open OMA.S_mse_2692080

private noncomputable def term (k : ℕ) : ℝ :=
  Real.exp (-((k + 1 : ℕ) : ℝ)) /
    (((k + 1 : ℕ) : ℝ) ^ (k + 1) * Real.sqrt ((k + 1 : ℕ) : ℝ))

private lemma exp_one_div_16_bounds :
    (1064494458917859429563 / 1000000000000000000000 : ℝ) ≤ Real.exp (1 / 16 : ℝ) ∧ Real.exp (1 / 16 : ℝ) ≤ (266123614729464857391 / 250000000000000000000 : ℝ) := by
  have hbd := Real.exp_bound (x := (1 / 16 : ℝ)) (n := 16) (by norm_num) (by norm_num)
  rw [abs_le] at hbd
  have hsum : (∑ m ∈ Finset.range 16, (1 / 16 : ℝ) ^ m / (m.factorial : ℝ)) = (1604880706443526238206603522801 / 1507645899890367707813511168000 : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hsum, show (16 : ℕ).succ = (17 : ℕ) from rfl] at hbd
  have herr2 : |(1 / 16 : ℝ)| ^ 16 * (((17 : ℕ) : ℝ) / ((Nat.factorial 16 : ℝ) * (16 : ℕ))) = (17 / 6175317605950946131204141744128000 : ℝ) := by
    norm_num [Nat.factorial]
  rw [herr2] at hbd
  constructor <;> linarith

private lemma exp1_ge : (135914091422952261767 / 50000000000000000000 : ℝ) ≤ Real.exp 1 := by
  have h16 := exp_one_div_16_bounds.1
  have hpow : ((1064494458917859429563 / 1000000000000000000000 : ℝ)) ^ 16 ≤ (Real.exp (1 / 16 : ℝ)) ^ 16 :=
    pow_le_pow_left₀ (by norm_num) h16 16
  have hexp : (Real.exp (1 / 16 : ℝ)) ^ 16 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp] at hpow
  have hnum : (135914091422952261767 / 50000000000000000000 : ℝ) ≤ ((1064494458917859429563 / 1000000000000000000000 : ℝ)) ^ 16 := by norm_num
  linarith

private lemma exp1_le : Real.exp 1 ≤ (271828182845904523539 / 100000000000000000000 : ℝ) := by
  have h16 := exp_one_div_16_bounds.2
  have hpow : (Real.exp (1 / 16 : ℝ)) ^ 16 ≤ ((266123614729464857391 / 250000000000000000000 : ℝ)) ^ 16 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h16 16
  have hexp : (Real.exp (1 / 16 : ℝ)) ^ 16 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp] at hpow
  have hnum : ((266123614729464857391 / 250000000000000000000 : ℝ)) ^ 16 ≤ (271828182845904523539 / 100000000000000000000 : ℝ) := by norm_num
  linarith

/-- Uniform lower bound for the `k`-th term from the upper bounds on `e` and on `√(k+1)`. -/
private lemma lb (k : ℕ) (s : ℝ) (hs : 0 ≤ s ∧ ((k + 1 : ℕ) : ℝ) ≤ s ^ 2) :
    1 / ((271828182845904523539 / 100000000000000000000 : ℝ) ^ (k + 1) *
      (((k + 1 : ℕ) : ℝ) ^ (k + 1) * s)) ≤ term k := by
  unfold term
  rw [Real.exp_neg, ← Real.exp_one_pow, ← one_div, div_div]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le exp1_le _)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 hs) (by positivity)) (by positivity) (by positivity))

private lemma rhs_upper :
    (-92 - 95 * Real.exp 1 + 86 * (Real.exp 1) ^ 2) /
      (2 * (130 - 4 * Real.exp 1 + 33 * (Real.exp 1) ^ 2)) ≤ (1426110254022133110992043451008932018634403 / 3629657239508752765534043999272357475022148 : ℝ) := by
  have hlo := exp1_ge
  have hhi := exp1_le
  have hsq_lo : (135914091422952261767 / 50000000000000000000 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hlo 2
  have hsq_hi : (Real.exp 1) ^ 2 ≤ (271828182845904523539 / 100000000000000000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hhi 2
  have hnum_le : -92 - 95 * Real.exp 1 + 86 * (Real.exp 1) ^ 2 ≤ (1426110254022133110992043451008932018634403 / 5000000000000000000000000000000000000000 : ℝ) := by
    linarith
  have hden_ge : (907414309877188191383510999818089368755537 / 1250000000000000000000000000000000000000 : ℝ) ≤ 2 * (130 - 4 * Real.exp 1 + 33 * (Real.exp 1) ^ 2) := by
    linarith
  have hnum_pos : 0 ≤ (1426110254022133110992043451008932018634403 / 5000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hden_pos : 0 < (907414309877188191383510999818089368755537 / 1250000000000000000000000000000000000000 : ℝ) := by norm_num
  have hdiv : (-92 - 95 * Real.exp 1 + 86 * (Real.exp 1) ^ 2) /
        (2 * (130 - 4 * Real.exp 1 + 33 * (Real.exp 1) ^ 2)) ≤
      (1426110254022133110992043451008932018634403 / 5000000000000000000000000000000000000000 : ℝ) / (907414309877188191383510999818089368755537 / 1250000000000000000000000000000000000000 : ℝ) :=
    div_le_div₀ hnum_pos hnum_le hden_pos hden_ge
  have heq : (1426110254022133110992043451008932018634403 / 5000000000000000000000000000000000000000 : ℝ) / (907414309877188191383510999818089368755537 / 1250000000000000000000000000000000000000 : ℝ) = (1426110254022133110992043451008932018634403 / 3629657239508752765534043999272357475022148 : ℝ) := by norm_num
  linarith

private theorem main_disproof : ¬ (type_of% @OMA.S_mse_2692080.main) := by
  intro hmain
  change (∑' k : ℕ, term k) = _ at hmain
  have r := rhs_upper
  have a := exp1_ge
  have b := exp1_le
  by_cases hS : Summable term
  · have hs := hS.sum_le_tsum (Finset.range 12) fun k _ => by unfold term; positivity
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
    have h0 := lb 0 1 (by norm_num)
    have h1 := lb 1 (141421356237309504881 / 100000000000000000000) (by norm_num)
    have h2 := lb 2 (173205080756887729353 / 100000000000000000000) (by norm_num)
    have h3 := lb 3 2 (by norm_num)
    have h4 := lb 4 (223606797749978969641 / 100000000000000000000) (by norm_num)
    have h5 := lb 5 (12247448713915890491 / 5000000000000000000) (by norm_num)
    have h6 := lb 6 (529150262213 / 200000000000) (by norm_num)
    have h7 := lb 7 (2828427124747 / 1000000000000) (by norm_num)
    have h8 := lb 8 3 (by norm_num)
    have h9 := lb 9 (3162277660169 / 1000000000000) (by norm_num)
    have h10 := lb 10 (26533 / 8000) (by norm_num)
    have h11 := lb 11 (1732051 / 500000) (by norm_num)
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    linarith
  · rw [tsum_eq_zero_of_not_summable hS] at hmain
    have : 0 < (-92 - 95 * Real.exp 1 + 86 * (Real.exp 1) ^ 2) /
        (2 * (130 - 4 * Real.exp 1 + 33 * (Real.exp 1) ^ 2)) := div_pos (by nlinarith) (by nlinarith)
    linarith

end OMA.P_mse_2692080

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2692080.main) :=
  OMA.P_mse_2692080.main_disproof
