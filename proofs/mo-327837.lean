import OMAStatements.S_mo_327837

open Filter Finset Real OMA.S_mo_327837

theorem OMA.solution : type_of% @OMA.S_mo_327837.main := by
  have bounds (n : ℕ) : (n : ℝ) - logb 2 (n + 1) ≤ f n ∧ f n ≤ n := by
    let s := range (n + 1)
    let b (k : ℕ) : ℝ := n.choose k
    let z : ℝ := 2 ^ n
    let w (k : ℕ) := b k / z
    have hz : 0 < z := by dsimp [z]; positivity
    have hb (k) (hk : k ∈ s) : 0 < b k := by
      dsimp [b]
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))
    have hsum : ∑ k ∈ s, w k = 1 := by
      simp only [w, ← sum_div]
      have h : ∑ k ∈ s, b k = z := by
        dsimp [s, b, z]
        exact_mod_cast Nat.sum_range_choose n
      rw [h, div_self hz.ne']
    have hf : f n = ∑ k ∈ s, w k * logb 2 (b k) := by
      simp only [f, w, s, b, z, ← sum_div, div_mul_eq_mul_div]
    have hlog : logb 2 z = n := by simp [z, logb_pow, logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    have hle (k) (hk : k ∈ s) : b k ≤ z := by
      dsimp [b,z]
      exact_mod_cast Nat.choose_le_two_pow n k
    have hw (k) (hk : k ∈ s) : 0 < w k := div_pos (hb k hk) hz
    have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun k hk => (hw k hk).le) hsum (p := fun k => (w k)⁻¹)
      (fun k hk => inv_pos.mpr (hw k hk))
    have hcount : ∑ k ∈ s, w k • (w k)⁻¹ = (n : ℝ) + 1 := by
      calc
        _ = ∑ k ∈ s, (1 : ℝ) := sum_congr rfl fun k hk => by simp [smul_eq_mul, (hw k hk).ne']
        _ = _ := by simp [s]
    rw [hcount] at hj
    have he : ∑ k ∈ s, w k • log (w k)⁻¹ = (n - f n) * log 2 := by
      have step (k) (hk : k ∈ s) :
          w k • log (w k)⁻¹ = w k * ((n : ℝ) - logb 2 (b k)) * log 2 := by
        rw [smul_eq_mul, log_inv, show log (w k) = log (b k) - log z from log_div (hb k hk).ne' hz.ne']
        have h₂ : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
        rw [← hlog, logb, logb]
        field_simp
        <;> ring
      rw [sum_congr rfl step]
      rw [← sum_mul]
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hsum, one_mul, ← hf]
    rw [he] at hj
    constructor
    · have ht : n - f n ≤ logb 2 (n+1) := (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr hj
      linarith
    · rw [hf, ← hlog]
      calc
        _ ≤ ∑ k ∈ s, w k * logb 2 z := sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (logb_le_logb_of_le (by norm_num) (hb k hk) (hle k hk)) (hw k hk).le
        _ = _ := by rw [← sum_mul, hsum, one_mul]
  refine ⟨bounds, ?_⟩
  have hl : Tendsto (fun n : ℕ => logb 2 n / n) atTop (nhds 0) :=
    (isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => (1 : ℝ) / n + logb 2 n / n) atTop (nhds 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).add hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => 1 - (1 / (n : ℝ) + logb 2 n / n)) (h := fun _ => (1 : ℝ))
    (by simpa using tendsto_const_nhds.sub hsmall) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb := logb_le_logb_of_le (b := (2:ℝ)) (by norm_num) (by positivity : (0:ℝ) < n+1)
      (by linarith : (n:ℝ)+1 ≤ 2*n)
    rw [logb_mul (by norm_num) hp.ne', logb_self_eq_one (by norm_num)] at hb
    have h := (bounds n).1
    apply (le_div_iff₀ hp).2
    rw [sub_mul, one_mul, add_mul, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply (div_le_iff₀ (by exact_mod_cast (by omega : 0 < n) : (0:ℝ) < n)).2
    simpa using (bounds n).2
