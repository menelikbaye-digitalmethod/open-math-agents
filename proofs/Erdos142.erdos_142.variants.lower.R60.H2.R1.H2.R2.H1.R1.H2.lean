import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2_H1_R1

namespace OMA.P_Erdos142_R60_H2_R1_H2_R2_H1_R1_H2

open Filter

private lemma inv_le_log_sub_log (n : ℕ) (hn : 2 ≤ n) :
    (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
  rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hdiv : ((n - 1 : ℕ) : ℝ) / (n : ℝ) - 1 = -((1 : ℝ) / (n : ℝ)) := by
    rw [hcast]
    field_simp
    ring
  linarith

private lemma sum_Icc_inv_le_log_sub (a : ℕ) (ha : 2 ≤ a) :
    ∀ d : ℕ, ∑ L ∈ Finset.Icc a (a + d), (1 : ℝ) / (L : ℝ) ≤
      Real.log ((a + d : ℕ) : ℝ) - Real.log ((a - 1 : ℕ) : ℝ)
  | 0 => by
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    exact inv_le_log_sub_log a ha
  | d + 1 => by
    have ih := sum_Icc_inv_le_log_sub a ha d
    have hstep := inv_le_log_sub_log (a + d + 1) (by omega)
    have hsub : a + d + 1 - 1 = a + d := by omega
    rw [hsub] at hstep
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega)]
    linarith

private lemma sum_Icc_inv_le_log (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ L ∈ Finset.Icc a b, (1 : ℝ) / (L : ℝ) ≤ Real.log (b : ℝ) := by
  have hs := sum_Icc_inv_le_log_sub a ha (b - a)
  rw [Nat.add_sub_of_le hab] at hs
  have hlog0 : 0 ≤ Real.log ((a - 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a - 1))
  linarith

theorem solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2_H1_R1.H2 := by
  intro δ hδ M
  let ε : ℝ := min (δ / 2) 1
  have hε_pos : 0 < ε := lt_min (by linarith) one_pos
  have hε_le_one : ε ≤ 1 := min_le_right _ _
  have hε_le_half : ε ≤ δ / 2 := min_le_left _ _
  let γ : ℝ := δ - ε
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    linarith
  let C : ℝ := 8 * (2 : ℝ) ^ (1 + δ)
  have hC_pos : 0 < C := by positivity
  let B : ℝ := C ^ (1 / γ)
  let N₀ : ℕ := max (M ^ 2) (max 4 (Nat.ceil (Real.exp B)))
  refine ⟨ε, hε_pos, hε_le_one, eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩⟩
  have hM2_le : M ^ 2 ≤ N := le_trans (le_max_left _ _) hN
  have h4_le : 4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hceil_le : Nat.ceil (Real.exp B) ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hM_le_sqrt : M ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by nlinarith)
  refine ⟨by omega, ?_⟩
  have h2_le_sqrt : 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have hsqrt_le : Nat.sqrt N + 1 ≤ N := by
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hexp_le : Real.exp B ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hceil_le)
  have hB_le_log : B ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos B) hexp_le
    simpa using h
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hC_eq : B ^ γ = C := by
    dsimp [B]
    rw [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
  have hC_le_rpow : C ≤ (Real.log (N : ℝ)) ^ γ := by
    rw [← hC_eq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hC_pos.le _) hB_le_log hγ_pos.le
  have hterm : ∀ L ∈ Finset.Icc (Nat.sqrt N + 1) N,
      ((L : ℝ) / (Real.log (L : ℝ)) ^ (1 + δ)) / (L : ℝ) ^ 2 ≤
        ((2 : ℝ) ^ (1 + δ) / (Real.log (N : ℝ)) ^ (1 + δ)) * ((1 : ℝ) / (L : ℝ)) := by
    intro L hL
    have hL_ge : Nat.sqrt N + 1 ≤ L := (Finset.mem_Icc.mp hL).1
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hNL2_nat : N ≤ L ^ 2 := by
      have hlt : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
      have hmul : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ L * L :=
        Nat.mul_le_mul hL_ge hL_ge
      nlinarith
    have hNL2 : (N : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hNL2_nat
    have hlog_le : Real.log (N : ℝ) / 2 ≤ Real.log (L : ℝ) := by
      have h := Real.log_le_log hN_pos hNL2
      rw [Real.log_pow] at h
      norm_num at h
      linarith
    have hdiv_rpow :
        (Real.log (N : ℝ)) ^ (1 + δ) / (2 : ℝ) ^ (1 + δ) ≤ (Real.log (L : ℝ)) ^ (1 + δ) := by
      rw [← Real.div_rpow hlogN_pos.le (by norm_num)]
      exact Real.rpow_le_rpow (by linarith) hlog_le (by linarith)
    have hinv_rpow :
        1 / (Real.log (L : ℝ)) ^ (1 + δ) ≤ (2 : ℝ) ^ (1 + δ) / (Real.log (N : ℝ)) ^ (1 + δ) := by
      have hdiv_pos : 0 < (Real.log (N : ℝ)) ^ (1 + δ) / (2 : ℝ) ^ (1 + δ) := by
        exact div_pos (Real.rpow_pos_of_pos hlogN_pos _) (Real.rpow_pos_of_pos (by norm_num) _)
      have hle := one_div_le_one_div_of_le hdiv_pos hdiv_rpow
      rwa [one_div_div] at hle
    calc
      ((L : ℝ) / (Real.log (L : ℝ)) ^ (1 + δ)) / (L : ℝ) ^ 2
        = (1 / (Real.log (L : ℝ)) ^ (1 + δ)) * ((1 : ℝ) / (L : ℝ)) := by
            field_simp
      _ ≤ ((2 : ℝ) ^ (1 + δ) / (Real.log (N : ℝ)) ^ (1 + δ)) * ((1 : ℝ) / (L : ℝ)) := by
            gcongr
  have hsum_terms :
      ∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N,
          ((L : ℝ) / (Real.log (L : ℝ)) ^ (1 + δ)) / (L : ℝ) ^ 2 ≤
        ((2 : ℝ) ^ (1 + δ) / (Real.log (N : ℝ)) ^ (1 + δ)) * Real.log (N : ℝ) := by
    calc
      ∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N,
          ((L : ℝ) / (Real.log (L : ℝ)) ^ (1 + δ)) / (L : ℝ) ^ 2
        ≤ ∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N,
            ((2 : ℝ) ^ (1 + δ) / (Real.log (N : ℝ)) ^ (1 + δ)) * ((1 : ℝ) / (L : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((2 : ℝ) ^ (1 + δ) / (Real.log (N : ℝ)) ^ (1 + δ)) *
            ∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N, (1 : ℝ) / (L : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ ((2 : ℝ) ^ (1 + δ) / (Real.log (N : ℝ)) ^ (1 + δ)) * Real.log (N : ℝ) := by
          gcongr
          exact sum_Icc_inv_le_log (Nat.sqrt N + 1) N (by omega) hsqrt_le
  have hsplit : (Real.log (N : ℝ)) ^ (1 + δ) =
      Real.log (N : ℝ) * ((Real.log (N : ℝ)) ^ ε * (Real.log (N : ℝ)) ^ γ) := by
    have h1d : 1 + δ = 1 + (ε + γ) := by
      dsimp [γ]
      ring
    rw [h1d, Real.rpow_add hlogN_pos, Real.rpow_one, Real.rpow_add hlogN_pos]
  calc
    (∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N,
        ((L : ℝ) / (Real.log (L : ℝ)) ^ (1 + δ)) / (L : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ ε
      ≤ (((2 : ℝ) ^ (1 + δ) / (Real.log (N : ℝ)) ^ (1 + δ)) * Real.log (N : ℝ)) *
          (Real.log (N : ℝ)) ^ ε := by gcongr
    _ = (2 : ℝ) ^ (1 + δ) / (Real.log (N : ℝ)) ^ γ := by
          rw [hsplit]
          have hlog_ne : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'
          have he_ne : (Real.log (N : ℝ)) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hlogN_pos _).ne'
          have hg_ne : (Real.log (N : ℝ)) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hlogN_pos _).ne'
          field_simp
    _ ≤ (2 : ℝ) ^ (1 + δ) / C := by gcongr
    _ = 1 / 8 := by
          dsimp [C]
          have h2_ne : (2 : ℝ) ^ (1 + δ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
          field_simp

end OMA.P_Erdos142_R60_H2_R1_H2_R2_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2_H1_R1.H2 :=
  OMA.P_Erdos142_R60_H2_R1_H2_R2_H1_R1_H2.solution
