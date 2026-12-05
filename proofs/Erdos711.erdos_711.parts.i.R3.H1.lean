import OMAReductions.R_Erdos711_erdos_711_parts_i_R3

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R3.H1 := by
  intro hcore
  classical
  let N : ℕ → ℕ := fun j => if hj : 1 ≤ j then Classical.choose (hcore j hj) else 0
  have hN_spec : ∀ j : ℕ, 1 ≤ j → ∀ n ≥ N j, ∀ m, ∃ L,
      Erdos711.HasDivisibleDistinctTuple n m L ∧ L ^ j ≤ n ^ (j + 1) := by
    intro j hj
    simp only [N, hj, ↓reduceDIte]
    exact Classical.choose_spec (hcore j hj)
  let S : ℕ → Finset ℕ := fun n => (Finset.Icc 1 n).filter (fun j => N j ≤ n)
  let K : ℕ → ℕ := fun n => if hne : (S n).Nonempty then (S n).max' hne else 0
  let error : ℕ → ℝ := fun n => if K n = 0 then 1 else 1 / (K n : ℝ)
  refine ⟨error, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨J0, hJ0⟩ := exists_nat_gt (1 / c)
    let J := max J0 1
    have hJ1 : 1 ≤ J := le_max_right J0 1
    filter_upwards [eventually_ge_atTop (max J (N J))] with n hn
    have hJ_mem : J ∈ S n := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hJ1, le_trans (le_max_left _ _) hn⟩, le_trans (le_max_right _ _) hn⟩
    have hne : (S n).Nonempty := ⟨J, hJ_mem⟩
    have hKJ : J ≤ K n := by
      simp only [K, hne, ↓reduceDIte]
      exact Finset.le_max' (S n) J hJ_mem
    have hK_pos : 0 < K n := lt_of_lt_of_le (by omega) hKJ
    have herr : error n = 1 / (K n : ℝ) := by
      simp only [error, hK_pos.ne', ↓reduceIte]
    rw [herr, Real.norm_of_nonneg (by positivity), norm_one, mul_one]
    have hK_pos_r : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast hK_pos
    rw [div_le_iff₀ hK_pos_r]
    have h1 : 1 < c * (J0 : ℝ) := by
      have := (div_lt_iff₀ hc).mp hJ0
      linarith
    have h2 : (J0 : ℝ) ≤ (K n : ℝ) := by
      exact_mod_cast le_trans (le_max_left J0 1) hKJ
    nlinarith
  · filter_upwards [eventually_ge_atTop (max 1 (N 1))] with n hn
    have h1_mem : 1 ∈ S n := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_trans (le_max_left _ _) hn⟩, le_trans (le_max_right _ _) hn⟩
    have hne : (S n).Nonempty := ⟨1, h1_mem⟩
    have hK_mem : K n ∈ S n := by
      simp only [K, hne, ↓reduceDIte]
      exact Finset.max'_mem (S n) hne
    have hK1 : 1 ≤ K n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hK_mem).1).1
    have hNK : N (K n) ≤ n := (Finset.mem_filter.mp hK_mem).2
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hK_pos : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast (by omega : 0 < K n)
    intro m
    obtain ⟨L, htuple, hpow⟩ := hN_spec (K n) hK1 n hNK m
    refine ⟨L, htuple, ?_⟩
    have herr : error n = 1 / (K n : ℝ) := by
      exact if_neg (by omega)
    rw [herr]
    have hpow_r : (L : ℝ) ^ (K n) ≤ ((n : ℝ) ^ (1 + 1 / (K n : ℝ))) ^ (K n) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 + 1 / (K n : ℝ))), ← Real.rpow_mul hn_pos.le,
          add_mul, one_mul, div_mul_cancel₀ _ hK_pos.ne']
      have heq : (K n : ℝ) + 1 = ((K n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [heq, Real.rpow_natCast]
      exact_mod_cast hpow
    exact le_of_pow_le_pow_left₀ (by omega) (Real.rpow_nonneg hn_pos.le _) hpow_r
