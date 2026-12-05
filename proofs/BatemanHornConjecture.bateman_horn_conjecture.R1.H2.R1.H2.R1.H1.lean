import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `BatemanHornConjecture.bateman_horn_conjecture.R1.H2.R1.H2.R1.H1`

We prove the general Abel-summation bridge from unweighted prime discrepancy
`|∑_{p < N} a p| ≤ C * N / (log N)^2` (`N ≥ 3`) to the finite prime-window Cauchy bound
`k * |∑_{m ≤ p < n} a p / p| ≤ 1`:
1. `abel_sum_Ico` proves exact summation by parts on `Finset.Ico m (m + d + 1)`.
2. `one_le_log_of_three_le` uses `Real.exp_one_lt_d9` to establish `1 ≤ Real.log n` for `n ≥ 3`.
3. `inv_mul_log_sq_le` combines `Real.log_le_sub_one_of_pos` at `j / (j + 1)` with `j + 1 ≤ 2 * j`
   to bound `1 / (j * (log (j + 1))^2) ≤ 2 * (1 / log j - 1 / log (j + 1))`.
4. Telescoping `∑ (1 / log j - 1 / log (j + 1))` gives `|∑_{m ≤ p < n} a p / p| ≤ 5 * C / log m`,
   and `Real.tendsto_log_atTop` provides `M ≥ 3` with `5 * C * k ≤ log M`.
-/

private lemma abel_sum_Ico (E : ℕ → ℝ) (m d : ℕ) :
    ∑ t ∈ Finset.Ico m (m + d + 1), (E (t + 1) - E t) / (t : ℝ) =
      E (m + d + 1) / ((m + d : ℕ) : ℝ) - E m / (m : ℝ) +
        ∑ j ∈ Finset.Ico m (m + d),
          E (j + 1) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
  induction d with
  | zero =>
    rw [add_zero, Finset.Ico_self, Finset.sum_empty, add_zero]
    rw [Finset.sum_Ico_succ_top (le_refl m), Finset.Ico_self, Finset.sum_empty, zero_add]
    ring
  | succ d ih =>
    have h1 : m + (d + 1) + 1 = (m + d + 1) + 1 := by omega
    have h2 : m + (d + 1) = (m + d) + 1 := by omega
    rw [h1, Finset.sum_Ico_succ_top (by omega), ih, h2, Finset.sum_Ico_succ_top (by omega)]
    push_cast
    ring

private lemma telescope_inv_log (m d : ℕ) :
    ∑ j ∈ Finset.Ico m (m + d),
        (1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ)) =
      1 / Real.log (m : ℝ) - 1 / Real.log ((m + d : ℕ) : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : m + (d + 1) = (m + d) + 1 := by omega
    rw [h, Finset.sum_Ico_succ_top (by omega), ih]
    ring

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have he : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : Real.exp 1 ≤ (n : ℝ) := le_of_lt (lt_of_lt_of_le he h3)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hle

private lemma inv_mul_log_sq_le {j : ℕ} (hj : 3 ≤ j) :
    (1 : ℝ) / ((j : ℝ) * (Real.log ((j + 1 : ℕ) : ℝ)) ^ 2) ≤
      2 * (1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hL0 : (1 : ℝ) ≤ Real.log (j : ℝ) := one_le_log_of_three_le hj
  have hL1 : (1 : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) := one_le_log_of_three_le (by omega)
  have hL_le : Real.log (j : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
    Real.log_le_log hj_pos (by exact_mod_cast Nat.le_succ j)
  have hlog_div : Real.log ((j : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ (j : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
  rw [Real.log_div hj_pos.ne' hj1_pos.ne'] at hlog_div
  have hsub : (j : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 = -(1 / ((j + 1 : ℕ) : ℝ)) := by
    push_cast
    have hne : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hdiff : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤
      Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) := by linarith
  have h2j : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
    have h3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    push_cast
    linarith
  have hinv_le : (1 : ℝ) / (j : ℝ) ≤ 2 / ((j + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hj_pos hj1_pos]
    linarith
  have hL0_ne : Real.log (j : ℝ) ≠ 0 := by linarith
  have hL1_ne : Real.log ((j + 1 : ℕ) : ℝ) ≠ 0 := by linarith
  have hstep1 : (1 : ℝ) / ((j : ℝ) * (Real.log ((j + 1 : ℕ) : ℝ)) ^ 2) ≤
      (2 / ((j + 1 : ℕ) : ℝ)) / (Real.log ((j + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hinv_le (by positivity)
  have hstep2 : (2 / ((j + 1 : ℕ) : ℝ)) / (Real.log ((j + 1 : ℕ) : ℝ)) ^ 2 ≤
      (2 * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ))) /
        (Real.log ((j + 1 : ℕ) : ℝ)) ^ 2 := by
    have hnum : 2 / ((j + 1 : ℕ) : ℝ) ≤ 2 * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) := by
      rw [div_eq_mul_one_div]
      linarith
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hstep3 : (2 * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ))) /
        (Real.log ((j + 1 : ℕ) : ℝ)) ^ 2 ≤
      (2 * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ))) /
        (Real.log (j : ℝ) * Real.log ((j + 1 : ℕ) : ℝ)) := by
    have hprod_le : Real.log (j : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) ≤
        (Real.log ((j + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) hprod_le
  have hstep4 : (2 * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ))) /
        (Real.log (j : ℝ) * Real.log ((j + 1 : ℕ) : ℝ)) =
      2 * (1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ)) := by
    field_simp [hL0_ne, hL1_ne]
  linarith

theorem OMA.solution : OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro a C hC hbound k _
  have htend : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (5 * C * (k : ℝ)))
  refine ⟨max 3 M₀, fun m n hm hmn => ?_⟩
  have hm3 : 3 ≤ m := le_trans (le_max_left 3 M₀) hm
  have hmM₀ : M₀ ≤ m := le_trans (le_max_right 3 M₀) hm
  have hlog_ge : 5 * C * (k : ℝ) ≤ Real.log (m : ℝ) := hM₀ m hmM₀
  have hlog_m1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le hm3
  by_cases heq : m = n
  · rw [heq, Finset.sdiff_self, Finset.sum_empty, abs_zero, mul_zero]
    norm_num
  · have hlt : m < n := lt_of_le_of_ne hmn heq
    let d : ℕ := n - m - 1
    have hn_eq : n = m + d + 1 := by omega
    let g : ℕ → ℝ := fun t => if t.Prime then a t else 0
    let E : ℕ → ℝ := fun t => ∑ j ∈ Finset.range t, g j
    have hE_eq : ∀ t : ℕ, E t = ∑ p ∈ Nat.primesBelow t, a p := by
      intro t
      dsimp only [E, g]
      rw [Nat.primesBelow_eq_filter_range, Finset.sum_filter]
    have hE_bound : ∀ t : ℕ, 3 ≤ t → |E t| ≤ C * (t : ℝ) / (Real.log (t : ℝ)) ^ 2 := by
      intro t ht
      rw [hE_eq t]
      exact hbound t ht
    have hsdiff_eq : Nat.primesBelow n \ Nat.primesBelow m = (Finset.Ico m n).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_sdiff, Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hpn, hp⟩, hnot⟩
        refine ⟨⟨?_, hpn⟩, hp⟩
        by_contra hpm
        exact hnot ⟨by omega, hp⟩
      · rintro ⟨⟨hmp, hpn⟩, hp⟩
        exact ⟨⟨hpn, hp⟩, fun ⟨hpm, _⟩ => by omega⟩
    have hsum_rew :
        ∑ p ∈ Nat.primesBelow n \ Nat.primesBelow m, a p / (p : ℝ) =
          ∑ t ∈ Finset.Ico m (m + d + 1), (E (t + 1) - E t) / (t : ℝ) := by
      rw [hsdiff_eq, ← hn_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hdiff_E : E (t + 1) - E t = g t := by
        dsimp only [E]
        rw [Finset.sum_range_succ]
        ring
      rw [hdiff_E]
      dsimp only [g]
      by_cases ht : t.Prime
      · simp [ht]
      · simp [ht]
    rw [hsum_rew, abel_sum_Ico E m d]
    have hmd_pos : (0 : ℝ) < ((m + d : ℕ) : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hL_md1 : Real.log (m : ℝ) ≤ Real.log ((m + d + 1 : ℕ) : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast (show m ≤ m + d + 1 by omega))
    have hterm1 : |E (m + d + 1) / ((m + d : ℕ) : ℝ)| ≤ 2 * C / Real.log (m : ℝ) := by
      rw [abs_div, abs_of_pos hmd_pos]
      have hE1 := hE_bound (m + d + 1) (by omega)
      have hratio : ((m + d + 1 : ℕ) : ℝ) / ((m + d : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hmd_pos]
        have h3 : (3 : ℝ) ≤ ((m + d : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + d by omega)
        push_cast at h3 ⊢
        linarith
      have hsq_ge : Real.log (m : ℝ) ≤ (Real.log ((m + d + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
      calc |E (m + d + 1)| / ((m + d : ℕ) : ℝ)
          ≤ (C * ((m + d + 1 : ℕ) : ℝ) / (Real.log ((m + d + 1 : ℕ) : ℝ)) ^ 2) /
              ((m + d : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hE1 hmd_pos.le
        _ = (C * (((m + d + 1 : ℕ) : ℝ) / ((m + d : ℕ) : ℝ))) /
              (Real.log ((m + d + 1 : ℕ) : ℝ)) ^ 2 := by ring
        _ ≤ (C * 2) / (Real.log ((m + d + 1 : ℕ) : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hC) (by positivity)
        _ ≤ (2 * C) / Real.log (m : ℝ) := by
            rw [mul_comm C 2]
            exact div_le_div_of_nonneg_left (by linarith) (by linarith) hsq_ge
    have hterm2 : |E m / (m : ℝ)| ≤ C / Real.log (m : ℝ) := by
      rw [abs_div, abs_of_pos hm_pos]
      have hEm := hE_bound m hm3
      have hsq_ge : Real.log (m : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by nlinarith
      calc |E m| / (m : ℝ)
          ≤ (C * (m : ℝ) / (Real.log (m : ℝ)) ^ 2) / (m : ℝ) :=
            div_le_div_of_nonneg_right hEm hm_pos.le
        _ = C / (Real.log (m : ℝ)) ^ 2 := by
            have hne : (m : ℝ) ≠ 0 := hm_pos.ne'
            field_simp [hne]
        _ ≤ C / Real.log (m : ℝ) :=
            div_le_div_of_nonneg_left hC (by linarith) hsq_ge
    have hterm3 :
        |∑ j ∈ Finset.Ico m (m + d), E (j + 1) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))| ≤
          2 * C / Real.log (m : ℝ) := by
      have habs_sum :
          |∑ j ∈ Finset.Ico m (m + d), E (j + 1) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))| ≤
            ∑ j ∈ Finset.Ico m (m + d), |E (j + 1) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      have hpt_le : ∀ j ∈ Finset.Ico m (m + d),
          |E (j + 1) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))| ≤
            2 * C * (1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ)) := by
        intro j hj
        have hj3 : 3 ≤ j := le_trans hm3 (Finset.mem_Ico.mp hj).1
        have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
        have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hdiff_eq : 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) =
            1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
          push_cast
          have hne1 : (j : ℝ) ≠ 0 := hj_pos.ne'
          have hne2 : (j : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne1, hne2]
          ring
        rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)))]
        have hEj := hE_bound (j + 1) (by omega)
        have hinv := inv_mul_log_sq_le hj3
        calc |E (j + 1)| * (1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)))
            ≤ (C * ((j + 1 : ℕ) : ℝ) / (Real.log ((j + 1 : ℕ) : ℝ)) ^ 2) *
                (1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hEj (by positivity)
          _ = C * (1 / ((j : ℝ) * (Real.log ((j + 1 : ℕ) : ℝ)) ^ 2)) := by
              have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := hj1_pos.ne'
              field_simp [hne]
          _ ≤ C * (2 * (1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hinv hC
          _ = 2 * C * (1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ)) := by ring
      have hlog_md_pos : (0 : ℝ) < Real.log ((m + d : ℕ) : ℝ) :=
        lt_of_lt_of_le (by norm_num) (one_le_log_of_three_le (by omega))
      calc |∑ j ∈ Finset.Ico m (m + d), E (j + 1) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))|
          ≤ ∑ j ∈ Finset.Ico m (m + d), |E (j + 1) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))| :=
            habs_sum
        _ ≤ ∑ j ∈ Finset.Ico m (m + d),
              2 * C * (1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hpt_le
        _ = 2 * C * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + d : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum, telescope_inv_log]
        _ ≤ 2 * C * (1 / Real.log (m : ℝ)) := by
            have hsub_le : 1 / Real.log (m : ℝ) - 1 / Real.log ((m + d : ℕ) : ℝ) ≤
                1 / Real.log (m : ℝ) := by
              have hpos : (0 : ℝ) < 1 / Real.log ((m + d : ℕ) : ℝ) := by positivity
              linarith
            exact mul_le_mul_of_nonneg_left hsub_le (by linarith)
        _ = 2 * C / Real.log (m : ℝ) := by ring
    have htotal :
        |E (m + d + 1) / ((m + d : ℕ) : ℝ) - E m / (m : ℝ) +
          ∑ j ∈ Finset.Ico m (m + d), E (j + 1) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))| ≤
          5 * C / Real.log (m : ℝ) := by
      have htri1 := abs_add_le
        (E (m + d + 1) / ((m + d : ℕ) : ℝ) - E m / (m : ℝ))
        (∑ j ∈ Finset.Ico m (m + d), E (j + 1) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)))
      have htri2 :
          |E (m + d + 1) / ((m + d : ℕ) : ℝ) - E m / (m : ℝ)| ≤
            |E (m + d + 1) / ((m + d : ℕ) : ℝ)| + |E m / (m : ℝ)| := by
        rw [sub_eq_add_neg]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      have hsum5 :
          2 * C / Real.log (m : ℝ) + C / Real.log (m : ℝ) + 2 * C / Real.log (m : ℝ) =
            5 * C / Real.log (m : ℝ) := by ring
      linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc (k : ℝ) *
          |E (m + d + 1) / ((m + d : ℕ) : ℝ) - E m / (m : ℝ) +
            ∑ j ∈ Finset.Ico m (m + d), E (j + 1) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))|
        ≤ (k : ℝ) * (5 * C / Real.log (m : ℝ)) := mul_le_mul_of_nonneg_left htotal hk_nn
      _ = (5 * C * (k : ℝ)) / Real.log (m : ℝ) := by ring
      _ ≤ Real.log (m : ℝ) / Real.log (m : ℝ) :=
          div_le_div_of_nonneg_right hlog_ge (by linarith)
      _ = 1 := div_self (by linarith)
