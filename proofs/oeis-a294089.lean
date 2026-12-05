import OMAStatements.S_oeis_a294089

open OMA.S_oeis_a294089 Real in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a294089.main) := by
  intro h
  apply h.2 6 (by norm_num)
  rw [a, dif_neg]
  rintro ⟨m, hm⟩
  let g : ℕ → ℝ := fun k => 1 / ((k + 1 : ℕ) : ℝ) ^ 12
  let f : ℕ → ℝ := fun k => chi (k + 1) / ((k + 1 : ℕ) : ℝ) ^ 12
  have hg0 : ∀ k, 0 ≤ g k := fun _ => by positivity
  have hbd (n : ℕ) : ∑ k ∈ Finset.range n, g (k + 6) ≤ 1 / 6 / 7 ^ 10 := by
    calc ∑ k ∈ Finset.range n, g (k + 6)
        ≤ ∑ k ∈ Finset.range n, (1 / (k + 6 : ℝ) - 1 / ((k + 1 : ℕ) + 6 : ℝ)) / 7 ^ 10 :=
          Finset.sum_le_sum fun k _ => by
            rw [show g (k + 6) = 1 / (k + 7 : ℝ) ^ 12 by dsimp [g]; push_cast; ring,
              show (1 / (k + 6 : ℝ) - 1 / ((k + 1 : ℕ) + 6 : ℝ)) / 7 ^ 10 =
                1 / (7 ^ 10 * ((k + 6) * (k + 7))) by push_cast; field_simp; ring]
            apply one_div_le_one_div_of_le (by positivity)
            have : (7 : ℝ) ^ 10 ≤ (k + 7 : ℝ) ^ 10 := by gcongr; linarith
            nlinarith [show (k + 7 : ℝ) ^ 12 = (k + 7) ^ 10 * (k + 7) ^ 2 by ring,
              sq_nonneg (k + 7 : ℝ), Nat.cast_nonneg (α := ℝ) k]
      _ = (1 / 6 - 1 / (n + 6 : ℝ)) / 7 ^ 10 := by
          rw [← Finset.sum_div, Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / (k + 6))]; norm_num
      _ ≤ 1 / 6 / 7 ^ 10 := div_le_div_of_nonneg_right
          (by linarith [show (0 : ℝ) ≤ 1 / (n + 6 : ℝ) by positivity]) (by positivity)
  have hgtail : ∑' k, g (k + 6) ≤ 1 / 6 / 7 ^ 10 := tsum_le_of_sum_range_le (fun _ => hg0 _) hbd
  have hgs6 : Summable fun k => g (k + 6) := summable_of_sum_range_le (fun _ => hg0 _) hbd
  have hgs : Summable g := (summable_nat_add_iff 6).1 hgs6
  have hfg : ∀ k, ‖f k‖ ≤ g k := fun k => by
    dsimp only [f, g]
    have hchi : |chi (k + 1)| ≤ 1 := by
      simp only [chi, legendreSym, quadraticChar_apply, quadraticCharFun]
      split_ifs <;> norm_num
    rw [norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    exact div_le_div_of_nonneg_right hchi (by positivity)
  have hfs : Summable f := hgs.of_norm_bounded hfg
  have hZ : ∑' k, g k = 2177318012662438338881 / 2176782336000000000000 + ∑' k, g (k + 6) :=
    (hgs.sum_add_tsum_nat_add 6).symm.trans (by congr 1; simp [g, Finset.sum_range_succ]; norm_num)
  have hS : s 6 = 990434158249 / 990677827584 + ∑' k, f (k + 6) :=
    (hfs.sum_add_tsum_nat_add 6).symm.trans
      (by congr 1; simp [f, Finset.sum_range_succ]; norm_num [chi])
  have hfn : Summable fun k => ‖f (k + 6)‖ := (summable_nat_add_iff 6).2 hfs.norm
  have hft : -(1 / 6 / 7 ^ 10) ≤ ∑' k, f (k + 6) ∧ ∑' k, f (k + 6) ≤ 1 / 6 / 7 ^ 10 :=
    abs_le.1 <| (norm_eq_abs _).symm.trans_le <|
      (norm_tsum_le_tsum_norm hfn).trans ((hfn.tsum_le_tsum (fun _ => hfg _) hgs6).trans hgtail)
  have hre : s 6 * sqrt 5 ^ 23 / (24 * ∑' k, g k) = (m : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast, ← hm, b, show e 6 = 23 by rfl,
      show (2 : ℂ) * (6 : ℕ) = 12 by norm_num, zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)]
    push_cast; simp [g]
  have hsq : sqrt 5 ^ 23 = 5 ^ 11 * sqrt 5 := by
    rw [show (23 : ℕ) = 2 * 11 + 1 by rfl, pow_succ, pow_mul, sq_sqrt (by norm_num)]
  have hsq_lo : (219602 / 98209 : ℝ) < sqrt 5 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have hsq_hi : sqrt 5 < 2889 / 1292 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have hgt0 : 0 ≤ ∑' k, g (k + 6) := tsum_nonneg fun _ => hg0 _
  have hm1 : ((4547054 : ℤ) : ℝ) < m := by
    rw [← hre, lt_div_iff₀ (by linarith), hsq]; push_cast
    nlinarith [show 990434158249 / 990677827584 - 1 / 6 / 7 ^ 10 ≤ s 6 by linarith]
  have hm2 : (m : ℝ) < ((4547055 : ℤ) : ℝ) := by
    rw [← hre, div_lt_iff₀ (by linarith), hsq]; push_cast
    nlinarith [show s 6 ≤ 990434158249 / 990677827584 + 1 / 6 / 7 ^ 10 by linarith]
  norm_cast at hm1 hm2
  omega
