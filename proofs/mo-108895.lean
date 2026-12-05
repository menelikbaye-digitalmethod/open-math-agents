import OMAStatements.S_mo_108895

/-!
Disproof of MathOverflow #108895: at `lam = 10`, the 3-point distribution
`nu = (1/20) delta_0 + (9/10) delta_10 + (1/20) delta_20` has mean `10` and variance `10`,
and satisfies `d_TV(Poisson(1), nu) <= 19/20 = 0.95`, whereas `d_TV(Poisson(1), Poisson(10)) > 0.96`.
-/

namespace MO108895

open OMA.S_mo_108895

private lemma poissonPMF_nonneg (lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ) :
    0 ≤ poissonPMF lam k := by
  unfold poissonPMF
  positivity

private lemma poissonPMF_summable (lam : ℝ) : Summable (poissonPMF lam) := by
  have h : (fun k : ℕ => Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) =
      fun k : ℕ => Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) := by
    ext k; ring
  unfold poissonPMF
  rw [h]
  exact (Real.summable_pow_div_factorial lam).mul_left (Real.exp (-lam))

private lemma poissonPMF_tsum (lam : ℝ) : ∑' k : ℕ, poissonPMF lam k = 1 := by
  have hexp : Real.exp lam = ∑' k : ℕ, lam ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    refine tsum_congr fun k => ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have h : (fun k : ℕ => poissonPMF lam k) =
      fun k : ℕ => Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) := by
    ext k; unfold poissonPMF; ring
  rw [h, tsum_mul_left, ← hexp, ← Real.exp_add]
  simp

private lemma tvDist_eq_one_sub_tsum_min {μ ν : ℕ → ℝ}
    (hμ0 : ∀ k, 0 ≤ μ k) (hν0 : ∀ k, 0 ≤ ν k)
    (hμs : Summable μ) (hνs : Summable ν)
    (hμ1 : ∑' k, μ k = 1) (hν1 : ∑' k, ν k = 1) :
    tvDist μ ν = 1 - ∑' k : ℕ, min (μ k) (ν k) := by
  have hmin_s : Summable (fun k : ℕ => min (μ k) (ν k)) :=
    Summable.of_nonneg_of_le (fun k => le_min (hμ0 k) (hν0 k)) (fun k => min_le_left _ _) hμs
  have habs : (fun k : ℕ => |μ k - ν k|) = fun k : ℕ => μ k + ν k - 2 * min (μ k) (ν k) := by
    ext k
    rcases le_total (μ k) (ν k) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  unfold tvDist
  rw [habs, Summable.tsum_sub (hμs.add hνs) (hmin_s.mul_left 2), Summable.tsum_add hμs hνs,
    tsum_mul_left, hμ1, hν1]
  ring

private noncomputable def nu (k : ℕ) : ℝ :=
  if k = 0 then 1 / 20 else if k = 10 then 9 / 10 else if k = 20 then 1 / 20 else 0

private lemma nu_nonneg (k : ℕ) : 0 ≤ nu k := by
  unfold nu
  split_ifs <;> norm_num

private lemma nu_zero_outside {k : ℕ} (hk : k ∉ Finset.range 21) : nu k = 0 := by
  rw [Finset.mem_range, not_lt] at hk
  unfold nu
  have h0 : k ≠ 0 := by omega
  have h10 : k ≠ 10 := by omega
  have h20 : k ≠ 20 := by omega
  simp [h0, h10, h20]

private lemma nu_moments : IsDistWithMoments nu 10 := by
  have hsum : ∀ f : ℕ → ℝ, Summable (fun k => f k * nu k) := by
    intro f
    refine summable_of_ne_finset_zero (s := Finset.range 21) fun k hk => ?_
    simp [nu_zero_outside hk]
  have htsum : ∀ f : ℕ → ℝ, ∑' k : ℕ, f k * nu k = ∑ k ∈ Finset.range 21, f k * nu k := by
    intro f
    refine tsum_eq_sum fun k hk => ?_
    simp [nu_zero_outside hk]
  refine ⟨nu_nonneg, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (fun k => nu k) = fun k => (1 : ℝ) * nu k := by ext k; ring
    rw [h1, htsum]
    norm_num [Finset.sum_range_succ, nu]
  · exact hsum (fun k => (k : ℝ))
  · rw [htsum]
    norm_num [Finset.sum_range_succ, nu]
  · exact hsum (fun k => ((k : ℝ) - 10) ^ 2)
  · rw [htsum]
    norm_num [Finset.sum_range_succ, nu]

private lemma nu_summable : Summable nu :=
  summable_of_ne_finset_zero (s := Finset.range 21) fun _ hk => nu_zero_outside hk

private lemma tvDist_nu_le : tvDist (poissonPMF 1) nu ≤ 19 / 20 := by
  rw [tvDist_eq_one_sub_tsum_min (poissonPMF_nonneg 1 zero_le_one) nu_nonneg
    (poissonPMF_summable 1) nu_summable (poissonPMF_tsum 1) nu_moments.2.1]
  have hmin_s : Summable (fun k : ℕ => min (poissonPMF 1 k) (nu k)) :=
    Summable.of_nonneg_of_le (fun k => le_min (poissonPMF_nonneg 1 zero_le_one k) (nu_nonneg k))
      (fun k => min_le_right _ _) nu_summable
  have h0_le : min (poissonPMF 1 0) (nu 0) ≤ ∑' k : ℕ, min (poissonPMF 1 k) (nu k) :=
    Summable.le_tsum hmin_s 0 (fun _ _ => le_min (poissonPMF_nonneg 1 zero_le_one _) (nu_nonneg _))
  have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hp0 : (1 / 20 : ℝ) ≤ poissonPMF 1 0 := by
    unfold poissonPMF
    rw [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, Real.exp_neg]
    have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
      rw [one_div]
      exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr hexp_lt
    linarith
  have hmin0 : (1 / 20 : ℝ) ≤ min (poissonPMF 1 0) (nu 0) :=
    le_min hp0 (by norm_num [nu])
  linarith

private lemma lt_tvDist_poisson10 : 19 / 20 < tvDist (poissonPMF 1) (poissonPMF 10) := by
  rw [tvDist_eq_one_sub_tsum_min (poissonPMF_nonneg 1 zero_le_one) (poissonPMF_nonneg 10 (by norm_num))
    (poissonPMF_summable 1) (poissonPMF_summable 10) (poissonPMF_tsum 1) (poissonPMF_tsum 10)]
  have hmin_s : Summable (fun k : ℕ => min (poissonPMF 1 k) (poissonPMF 10 k)) :=
    Summable.of_nonneg_of_le
      (fun k => le_min (poissonPMF_nonneg 1 zero_le_one k) (poissonPMF_nonneg 10 (by norm_num) k))
      (fun k => min_le_left _ _) (poissonPMF_summable 1)
  have hsplit := (Summable.sum_add_tsum_nat_add 4 hmin_s).symm
  have hhead : ∑ k ∈ Finset.range 4, min (poissonPMF 1 k) (poissonPMF 10 k) ≤
      ∑ k ∈ Finset.range 4, poissonPMF 10 k :=
    Finset.sum_le_sum fun k _ => min_le_right _ _
  have hhead_val : ∑ k ∈ Finset.range 4, poissonPMF 10 k = (683 / 3 : ℝ) * Real.exp (-10) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, poissonPMF]
    norm_num [Nat.factorial]
    ring
  have htail_s : Summable (fun k : ℕ => poissonPMF 1 (k + 4)) :=
    (summable_nat_add_iff 4).mpr (poissonPMF_summable 1)
  have htail : ∑' k : ℕ, min (poissonPMF 1 (k + 4)) (poissonPMF 10 (k + 4)) ≤
      ∑' k : ℕ, poissonPMF 1 (k + 4) := by
    refine Summable.tsum_le_tsum (fun k => min_le_left _ _) ?_ htail_s
    exact (summable_nat_add_iff 4).mpr hmin_s
  have htail_val : ∑' k : ℕ, poissonPMF 1 (k + 4) = 1 - (8 / 3 : ℝ) * Real.exp (-1) := by
    have h1 := Summable.sum_add_tsum_nat_add 4 (poissonPMF_summable 1)
    rw [poissonPMF_tsum 1] at h1
    have hs4 : ∑ k ∈ Finset.range 4, poissonPMF 1 k = (8 / 3 : ℝ) * Real.exp (-1) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, poissonPMF]
      norm_num [Nat.factorial]
      ring
    linarith
  have hexp10_gt : (22000 : ℝ) < Real.exp 10 := by
    have h1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.718 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hpow_eq : (Real.exp 1) ^ 10 = Real.exp 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow_eq] at hpow
    have h22000 : (22000 : ℝ) < (2.718 : ℝ) ^ 10 := by norm_num
    linarith
  have hexp_neg10 : Real.exp (-10) < 1 / 22000 := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos 10) (by norm_num)).mpr hexp10_gt
  have hexp_neg1 : 1 / 2.719 < Real.exp (-1) := by
    have h1 : Real.exp 1 < 2.719 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr h1
  have hsum_lt : ∑' k : ℕ, min (poissonPMF 1 k) (poissonPMF 10 k) < 1 / 20 := by
    linarith
  linarith

end MO108895

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_108895.main) := by
  intro hmain
  have hle := hmain 10 (by norm_num) MO108895.nu MO108895.nu_moments
  linarith [MO108895.tvDist_nu_le, MO108895.lt_tvDist_poisson10]
