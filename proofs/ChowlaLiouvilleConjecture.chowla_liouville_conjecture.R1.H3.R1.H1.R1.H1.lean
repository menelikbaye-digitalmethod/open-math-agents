import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1.H1.R1.H1`

Brackets each sufficiently large `N ≥ u M` between consecutive scales `u m ≤ N < u (m + 1)` with
`M ≤ m`. Splitting `Icc 1 N = Icc 1 (u m) ∪ Ioc (u m) N`, the prefix average is bounded by `ε / 2`
and the bounded tail `|∑_{n ∈ Ioc (u m) N} a n| ≤ u (m + 1) - u m` contributes at most
`(u (m + 1) / u m - 1) < ε / 2`.
-/

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H1_R1.H1 := by
  intro a u ha hu0 hu_mono hrat htend
  have hid : ∀ m : ℕ, m ≤ u m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hlt : u m < u (m + 1) := hu_mono (Nat.lt_succ_self m)
      omega
  rw [Metric.tendsto_atTop] at hrat htend ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := htend (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂⟩ := hrat (ε / 2) (half_pos hε)
  let M : ℕ := max M₁ M₂
  refine ⟨u M, fun N hN => ?_⟩
  have hex : ∃ j : ℕ, N < u j := ⟨N + 1, lt_of_lt_of_le (Nat.lt_succ_self N) (hid (N + 1))⟩
  let j : ℕ := Nat.find hex
  have hj_gt : N < u j := Nat.find_spec hex
  have hj_ne : j ≠ 0 := by
    intro hj0
    have h0M : u 0 ≤ u M := hu_mono.monotone (Nat.zero_le M)
    rw [hj0] at hj_gt
    omega
  let m : ℕ := j - 1
  have hjm : m + 1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj_ne)
  have hum_le : u m ≤ N := Nat.le_of_not_lt (Nat.find_min hex (show m < j by omega))
  have hN_lt : N < u (m + 1) := by rwa [hjm]
  have hm_ge : M ≤ m := by
    by_contra hlt
    have hle : m + 1 ≤ M := by omega
    have hu_le : u (m + 1) ≤ u M := hu_mono.monotone hle
    omega
  have hum_ge1 : 1 ≤ u m := le_trans hu0 (hu_mono.monotone (Nat.zero_le m))
  have hu_pos : (0 : ℝ) < (u m : ℝ) := by exact_mod_cast (show 0 < u m by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hdisj : Disjoint (Finset.Icc 1 (u m)) (Finset.Ioc (u m) N) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx hy
    omega
  have hunion : Finset.Icc 1 N = Finset.Icc 1 (u m) ∪ Finset.Ioc (u m) N := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  set S₁ : ℝ := ∑ n ∈ Finset.Icc 1 (u m), a n
  set S₂ : ℝ := ∑ n ∈ Finset.Ioc (u m) N, a n
  have hsplit : (∑ n ∈ Finset.Icc 1 N, a n) = S₁ + S₂ := by
    rw [hunion, Finset.sum_union hdisj]
  have hdist1 : |S₁ / (u m : ℝ)| < ε / 2 := by
    have h1 := hM₁ m (le_trans (le_max_left M₁ M₂) hm_ge)
    rwa [Real.dist_eq, sub_zero] at h1
  have hdist2 : |(u (m + 1) : ℝ) / (u m : ℝ) - 1| < ε / 2 := by
    have h2 := hM₂ m (le_trans (le_max_right M₁ M₂) hm_ge)
    rwa [Real.dist_eq] at h2
  have hS1_lt : |S₁| < (ε / 2) * (u m : ℝ) := by
    have h1 : |S₁| / (u m : ℝ) < ε / 2 := by
      rwa [abs_div, abs_of_pos hu_pos] at hdist1
    exact (div_lt_iff₀ hu_pos).mp h1
  have hgap : (u (m + 1) : ℝ) - (u m : ℝ) < (ε / 2) * (u m : ℝ) := by
    have h1 : (u (m + 1) : ℝ) / (u m : ℝ) - 1 < ε / 2 :=
      lt_of_le_of_lt (le_abs_self _) hdist2
    have h2 : ((u (m + 1) : ℝ) - (u m : ℝ)) / (u m : ℝ) < ε / 2 := by
      rwa [sub_div, div_self hu_pos.ne']
    exact (div_lt_iff₀ hu_pos).mp h2
  have hS2_le : |S₂| ≤ (N : ℝ) - (u m : ℝ) := by
    have h1 : |S₂| ≤ ∑ _n ∈ Finset.Ioc (u m) N, (1 : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ha n)
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hum_le] at h1
    exact h1
  have hS2_lt : |S₂| < (ε / 2) * (u m : ℝ) := by
    have hNu : (N : ℝ) ≤ (u (m + 1) : ℝ) := by exact_mod_cast hN_lt.le
    linarith
  have huN : (u m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hum_le
  have hnum : |S₁ + S₂| < ε * (N : ℝ) := by
    have htri : |S₁ + S₂| ≤ |S₁| + |S₂| := abs_add_le S₁ S₂
    have hmul : ε * (u m : ℝ) ≤ ε * (N : ℝ) := mul_le_mul_of_nonneg_left huN hε.le
    linarith
  rw [Real.dist_eq, sub_zero, hsplit, abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
  exact hnum
