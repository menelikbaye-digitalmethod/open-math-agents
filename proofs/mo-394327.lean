import OMAStatements.S_mo_394327

open Matrix OMA.S_mo_394327

private def P : Fin 12 → ℕ :=
  ![7161211920, 5560470432, 4232596896, 5643462528, 6846847920, 3989033136,
    6843751200, 5238124320, 3926868660, 2697243120, 2697243120, 2579971680]

private def N : Fin 12 → ℕ :=
  ![5728969536, 7054328160, 4170352824, 7054328160, 5318710848, 4108108752,
    5394486240, 6743107800, 3869957520, 2737500480, 2619062160, 2617912440]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394327.main) := fun h => by
  let A (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i =>
    let x : ℝ := i.1 + 1; ![1, (x + 65) ^ t, ((x + 65) * (x + 64)) ^ t, ((x + 65) * (x + 64) * (x + 1)) ^ t]
  let D (t : ℝ) : ℝ := (∑ i, (P i : ℝ) ^ t) - ∑ i, (N i : ℝ) ^ t
  have hrp {n : ℕ} : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hD32 : D (3 / 2) < 0 := by
    let U : Fin 12 → ℕ := ![6060099975, 4146362840, 2753660303, 4239537378, 5665471020, 2519425182, 5661627851, 3791086577, 2460761730, 1400812928, 1400812928, 1310455894]
    let L : Fin 12 → ℕ := ![4336254557, 5924933606, 2693141663, 5924933606, 3878908818, 2633072988, 3962097280, 5537199283, 2407461201, 1432291141, 1340351513, 1339469025]
    have u : ∑ i, (P i : ℝ) ^ (3 / 2 : ℝ) ≤ ∑ i, ((100000 * U i : ℕ) : ℝ) := Finset.sum_le_sum fun i _ =>
      (sq_le_sq₀ (Real.rpow_nonneg (by positivity) _) (by positivity)).1 (by rw [hrp]; exact_mod_cast (by decide : ∀ i, P i ^ 3 ≤ (100000 * U i) ^ 2) i)
    have l : ∑ i, ((100000 * L i : ℕ) : ℝ) ≤ ∑ i, (N i : ℝ) ^ (3 / 2 : ℝ) := Finset.sum_le_sum fun i _ =>
      (sq_le_sq₀ (by positivity) (Real.rpow_nonneg (by positivity) _)).1 (by rw [hrp]; exact_mod_cast (by decide : ∀ i, (100000 * L i) ^ 2 ≤ N i ^ 3) i)
    have hs : (∑ i, ((100000 * U i : ℕ) : ℝ)) < ∑ i, ((100000 * L i : ℕ) : ℝ) := by
      exact_mod_cast (by decide : ∑ i, 100000 * U i < ∑ i, 100000 * L i)
    dsimp [D]; linarith
  have hD1 : 0 < D 1 := by
    have hr : (∑ i, (N i : ℝ)) + 12 = ∑ i, (P i : ℝ) := by exact_mod_cast (by decide : (∑ i, N i) + 12 = ∑ i, P i)
    simp only [D, Real.rpow_one]; linarith
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' (f := D) (a := 1) (b := 3 / 2) (by norm_num)
    ((continuous_finset_sum _ fun i _ => Real.continuous_const_rpow (Nat.cast_ne_zero.2 ((by decide : ∀ i, P i ≠ 0) i))).sub
      (continuous_finset_sum _ fun i _ => Real.continuous_const_rpow (Nat.cast_ne_zero.2 ((by decide : ∀ i, N i ≠ 0) i)))).continuousOn ⟨hD32, hD1⟩
  have hdet : (A t).det = D t := by
    rw [det_succ_row_zero]; simp [det_fin_three, A, D, P, N, Fin.succAbove, Fin.sum_univ_succ]
    ring_nf; simp (disch := positivity) only [← Real.mul_rpow]; norm_num; ring
  obtain ⟨c, hc, hz⟩ := (exists_mulVec_eq_zero_iff (M := A t)).2 (hdet.trans he)
  have h4 := (h 65 64 1 (.inr (by decide)) t ht.1 c hc).2 {1, 2, 3, 4} fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine ⟨by omega, ?_⟩
    have hi := congrFun hz ⟨x - 1, by omega⟩
    rcases hx with rfl | rfl | rfl | rfl <;>
      · simp [mulVec, dotProduct, Fin.sum_univ_four, A, f] at hi ⊢
        convert hi using 1; simp (disch := positivity) only [mul_assoc, ← Real.mul_rpow]; norm_num; ring
  simp at h4
