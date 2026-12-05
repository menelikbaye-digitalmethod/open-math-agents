import OMAStatements.S_mo_182967

open OMA.S_mo_182967

theorem OMA.solution : type_of% @OMA.S_mo_182967.main := by
  intro a b c ha hb hc
  classical
  let f := fun n : ℕ => ((n : ℝ) + (c + 1)) ^ b
  have hpos (n : ℕ) : 0 < (n : ℝ) + (c+1) := by positivity
  have hf : Summable f := by
    have h := (Real.summable_one_div_nat_add_rpow (c+1) (-b)).2 (by linarith)
    simpa [f, abs_of_pos (hpos _), Real.rpow_neg (hpos _).le] using h
  have hn : Summable (fun n => ‖a * f n‖) := by
    simpa [f, Real.norm_eq_abs, abs_of_pos ha, abs_of_nonneg (Real.rpow_nonneg (hpos _).le b)] using hf.mul_left a
  have hs := summable_finsetProd_of_summable_norm hn
  refine ⟨_, hasProd_one_add_of_hasSum_prod hs.hasSum, ?_⟩
  have h := hs.hasSum.tsum_fiberwise Finset.card
  apply h.congr_fun
  intro k
  symm
  change (∑' s : {s : Finset ℕ // s.card = k}, ∏ n ∈ s.val, (a * f n)) = a^k * coefficient b c k
  unfold coefficient
  rw [← tsum_mul_left]
  apply tsum_congr
  intro s
  rw [Finset.prod_mul_distrib, Finset.prod_const, s.property]
