import OMAStatements.S_mo_3901

/-
Crux: For every s d q : ℝ,
  (1 + |(1 / 3 : ℝ) * s| + |(1 / 3 : ℝ) * s + d|) ^ q ≤
    max 1 ((4 : ℝ) ^ (-q)) * (1 + |s| + |d|) ^ q.
-/

open scoped BigOperators

private theorem growth_power_le (s d q : ℝ) :
    (1 + |(1 / 3 : ℝ) * s| + |(1 / 3 : ℝ) * s + d|) ^ q ≤
      max 1 ((4 : ℝ) ^ (-q)) * (1 + |s| + |d|) ^ q := by
  let u : ℝ := (1 / 3 : ℝ) * s
  let A : ℝ := 1 + |u| + |u + d|
  let B : ℝ := 1 + |s| + |d|
  change A ^ q ≤ max 1 ((4 : ℝ) ^ (-q)) * B ^ q
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hu : |u| = |s| / 3 := by
    dsimp [u]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    ring
  have hAB : A ≤ B := by
    dsimp [A, B]
    linarith [abs_add_le u d, abs_nonneg s]
  have hd : |d| ≤ |u + d| + |u| := by
    calc
      |d| = |(u + d) + -u| := by rw [show (u + d) + -u = d by ring]
      _ ≤ |u + d| + |u| := by simpa only [abs_neg] using abs_add_le (u + d) (-u)
  have hBA : B ≤ 4 * A := by
    dsimp [A, B]
    linarith [abs_nonneg (u + d)]
  have hBq : 0 ≤ B ^ q := Real.rpow_nonneg hB.le _
  by_cases hq : 0 ≤ q
  · calc
      A ^ q ≤ B ^ q := Real.rpow_le_rpow hA.le hAB hq
      _ = 1 * B ^ q := (one_mul _).symm
      _ ≤ max 1 ((4 : ℝ) ^ (-q)) * B ^ q :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hBq
  · have hquarter : B / 4 ≤ A :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by linarith only [hBA])
    calc
      A ^ q ≤ (B / 4) ^ q :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hquarter (le_of_not_ge hq)
      _ = (4 : ℝ) ^ (-q) * B ^ q := by
        rw [Real.div_rpow hB.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
          div_eq_mul_inv, mul_comm]
      _ ≤ max 1 ((4 : ℝ) ^ (-q)) * B ^ q :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hBq

theorem OMA.solution : type_of% @OMA.S_mo_3901.main := by
  intro p δ C _ _ hC
  let factor : ℝ := max 1 ((4 : ℝ) ^ (-(p - δ)))
  have hfactor : 0 < factor := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C * factor, mul_pos hC hfactor, ?_⟩
  intro φ _ hφ n _ x η _ hη
  let s : ℝ := ∑ i, x i
  let d : ℝ := ∑ i, (η i - 1 / 3) * x i
  change |φ ((1 / 3 : ℝ) * s) - φ (∑ i ∈ Finset.univ.filter (fun i => η i = 1), x i)| ≤
    (C * factor) * (1 + |s| + |d|) ^ (p - δ) * |d| ^ δ
  have hselected : (∑ i ∈ Finset.univ.filter (fun i => η i = 1), x i) = ∑ i, η i * x i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases hη i with hi | hi
    · simp [hi]
    · simp [hi]
  have hcenter : d = (∑ i, η i * x i) - (1 / 3 : ℝ) * s := by
    simp only [d, s, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have harg : (∑ i, η i * x i) = (1 / 3 : ℝ) * s + d := by
    linarith only [hcenter]
  rw [hselected, harg]
  have hdiff : |(1 / 3 : ℝ) * s - ((1 / 3 : ℝ) * s + d)| = |d| := by
    rw [show (1 / 3 : ℝ) * s - ((1 / 3 : ℝ) * s + d) = -d by ring, abs_neg]
  calc
    _ ≤ C * (1 + |(1 / 3 : ℝ) * s| + |(1 / 3 : ℝ) * s + d|) ^ (p - δ) * |d| ^ δ := by
      simpa only [hdiff] using hφ ((1 / 3 : ℝ) * s) ((1 / 3 : ℝ) * s + d)
    _ ≤ (C * factor) * (1 + |s| + |d|) ^ (p - δ) * |d| ^ δ := by
      rw [mul_assoc C factor]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (growth_power_le s d (p - δ)) hC.le)
        (Real.rpow_nonneg (abs_nonneg d) _)
