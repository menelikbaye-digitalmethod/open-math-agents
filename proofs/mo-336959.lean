import OMAStatements.S_mo_336959
import Mathlib

open OMA.S_mo_336959 Filter
open scoped Topology

private lemma norm_phase (n : ℕ) : ‖phase n‖ = 1 := by
  unfold phase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_exp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  set u : ℝ := (a - b) / 2
  set v : ℝ := (a + b) / 2
  have ha : Complex.I * (a : ℂ) = (v : ℂ) * Complex.I + (u : ℂ) * Complex.I := by
    simp only [u, v]; push_cast; ring
  have hb : Complex.I * (b : ℂ) = (v : ℂ) * Complex.I + ((-u : ℝ) : ℂ) * Complex.I := by
    simp only [u, v]; push_cast; ring
  have hfactor :
      Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
        Complex.exp ((v : ℂ) * Complex.I) * (2 * (Real.sin u : ℂ) * Complex.I) := by
    rw [ha, hb, Complex.exp_add, Complex.exp_add, ← mul_sub,
      Complex.exp_mul_I (u : ℂ), Complex.exp_mul_I ((-u : ℝ) : ℂ)]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have hsin : |Real.sin u| ≤ |u| := Real.abs_sin_le_abs
  have hu : 2 * |u| = |a - b| := by
    simp only [u, abs_div, Nat.abs_ofNat]
    ring
  linarith

private lemma partialSum_succ_sub {n : ℕ} (hn : 1 ≤ n) :
    partialSum (n + 1) - partialSum n = phase (n + 1) := by
  unfold partialSum
  have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  ring

private lemma not_exists_tendsto_partialSum :
    ¬ ∃ z : ℂ, Tendsto partialSum atTop (𝓝 z) := by
  rintro ⟨z, hz⟩
  have hz1 : Tendsto (fun n => partialSum (n + 1)) atTop (𝓝 z) :=
    hz.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun n => partialSum (n + 1) - partialSum n) atTop (𝓝 0) := by
    simpa only [sub_self] using hz1.sub hz
  have hnorm : Tendsto (fun n => ‖partialSum (n + 1) - partialSum n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hdiff.norm
  have hev : (fun n => ‖partialSum (n + 1) - partialSum n‖) =ᶠ[atTop] fun _ => (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [partialSum_succ_sub hn, norm_phase]
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := hnorm.congr' hev
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

private lemma tendsto_partialSum_div_sub_phase :
    Tendsto (fun n : ℕ => partialSum n / (n : ℂ) - phase n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (max (8 / ε) 2)
  have hM_eps : 8 / ε < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
  have hM_two : (2 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
  have hM_ge : 2 ≤ M := by exact_mod_cast hM_two.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  set C : ℝ := 4 * Real.pi * Real.log (M : ℝ) / ε
  have hC_pos : 0 < C := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (4 / ε) ((M : ℝ) * Real.exp C))
  refine ⟨max (2 * M) N0, fun n hn => ?_⟩
  rw [dist_zero_right]
  have hn_2M : 2 * M ≤ n := le_trans (le_max_left _ _) hn
  have hn_N0 : N0 ≤ n := le_trans (le_max_right _ _) hn
  have hn_ge2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_eps : 4 / ε < (n : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN0) (by exact_mod_cast hn_N0)
  have hn_exp : (M : ℝ) * Real.exp C < (n : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN0) (by exact_mod_cast hn_N0)
  set m : ℕ := n / M
  have hm_ge2 : 2 ≤ m := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hm_le_n : m ≤ n := Nat.div_le_self n M
  have hsplit : Finset.Icc 2 n = Finset.Icc 2 m ∪ Finset.Ioc m n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 2 m) (Finset.Ioc m n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
    omega
  have hrew :
      partialSum n / (n : ℂ) - phase n =
        ((∑ k ∈ Finset.Icc 2 m, (phase k - phase n)) +
          (∑ k ∈ Finset.Ioc m n, (phase k - phase n)) - phase n) / (n : ℂ) := by
    have hcard : ((Finset.Icc 2 n).card : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.card_Icc]
      have hsub : n + 1 - 2 = n - 1 := by omega
      rw [hsub, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hsum :
        partialSum n - (n : ℂ) * phase n =
          (∑ k ∈ Finset.Icc 2 n, (phase k - phase n)) - phase n := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      unfold partialSum
      ring
    rw [← Finset.sum_union hdisj, ← hsplit, ← hsum]
    field_simp [hn_ne]
  rw [hrew, norm_div, Complex.norm_natCast]
  have htri :
      ‖(∑ k ∈ Finset.Icc 2 m, (phase k - phase n)) +
        (∑ k ∈ Finset.Ioc m n, (phase k - phase n)) - phase n‖ ≤
      ‖∑ k ∈ Finset.Icc 2 m, (phase k - phase n)‖ +
        ‖∑ k ∈ Finset.Ioc m n, (phase k - phase n)‖ + ‖phase n‖ := by
    calc
      ‖(∑ k ∈ Finset.Icc 2 m, (phase k - phase n)) +
          (∑ k ∈ Finset.Ioc m n, (phase k - phase n)) - phase n‖
        ≤ ‖(∑ k ∈ Finset.Icc 2 m, (phase k - phase n)) +
            (∑ k ∈ Finset.Ioc m n, (phase k - phase n))‖ + ‖phase n‖ := norm_sub_le _ _
      _ ≤ ‖∑ k ∈ Finset.Icc 2 m, (phase k - phase n)‖ +
            ‖∑ k ∈ Finset.Ioc m n, (phase k - phase n)‖ + ‖phase n‖ := by
          gcongr
          exact norm_add_le _ _
  have hlow :
      ‖∑ k ∈ Finset.Icc 2 m, (phase k - phase n)‖ ≤ 2 * ((n : ℝ) / (M : ℝ)) := by
    calc
      ‖∑ k ∈ Finset.Icc 2 m, (phase k - phase n)‖
        ≤ ∑ k ∈ Finset.Icc 2 m, ‖phase k - phase n‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 2 m, (2 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc ‖phase k - phase n‖ ≤ ‖phase k‖ + ‖phase n‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_phase, norm_phase]; norm_num
      _ = ((Finset.Icc 2 m).card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * 2 := by
          gcongr
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : m + 1 - 2 ≤ m)
      _ ≤ ((n : ℝ) / (M : ℝ)) * 2 := by
          gcongr
          rw [le_div_iff₀ hM_pos]
          exact_mod_cast Nat.div_mul_le_self n M
      _ = 2 * ((n : ℝ) / (M : ℝ)) := by ring
  set A : ℝ := Real.log ((n : ℝ) / (M : ℝ))
  have hdiv_gt_exp : Real.exp C < (n : ℝ) / (M : ℝ) := (lt_div_iff₀' hM_pos).mpr hn_exp
  have hA_gt_C : C < A := by
    have h := Real.log_lt_log (Real.exp_pos C) hdiv_gt_exp
    rwa [Real.log_exp] at h
  have hA_pos : 0 < A := lt_trans hC_pos hA_gt_C
  have hhigh :
      ‖∑ k ∈ Finset.Ioc m n, (phase k - phase n)‖ ≤
        (n : ℝ) * (Real.pi * (Real.log (M : ℝ) / A)) := by
    have hterm : ∀ k ∈ Finset.Ioc m n,
        ‖phase k - phase n‖ ≤ Real.pi * (Real.log (M : ℝ) / A) := by
      intro k hk
      simp only [Finset.mem_Ioc] at hk
      have hk_gt : (n : ℝ) / (M : ℝ) < (k : ℝ) := by
        rw [div_lt_iff₀' hM_pos]
        have hlt : n < M * (m + 1) := Nat.lt_mul_div_succ n (by omega)
        have hle : M * (m + 1) ≤ M * k := Nat.mul_le_mul_left M (by omega)
        exact_mod_cast lt_of_lt_of_le hlt hle
      have hdiv_pos : 0 < (n : ℝ) / (M : ℝ) := div_pos hn_pos hM_pos
      have hk_pos : 0 < (k : ℝ) := lt_trans hdiv_pos hk_gt
      have hlog_k_gt : A < Real.log (k : ℝ) := Real.log_lt_log hdiv_pos hk_gt
      have hlog_k_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hk_pos (by exact_mod_cast hk.2)
      have hlog_k_pos : 0 < Real.log (k : ℝ) := lt_trans hA_pos hlog_k_gt
      have hlog_n_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog_k_pos hlog_k_le
      have hlog_n_eq : Real.log (n : ℝ) = A + Real.log (M : ℝ) := by
        have hmul : (n : ℝ) = ((n : ℝ) / (M : ℝ)) * (M : ℝ) := by field_simp [hM_pos.ne']
        conv_lhs => rw [hmul]
        exact Real.log_mul hdiv_pos.ne' hM_pos.ne'
      have hll_le : Real.log (Real.log (k : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
        Real.log_le_log hlog_k_pos hlog_k_le
      have hll_ge : Real.log A ≤ Real.log (Real.log (k : ℝ)) :=
        Real.log_le_log hA_pos hlog_k_gt.le
      have hdiff_le : Real.log (Real.log (n : ℝ)) - Real.log A ≤ Real.log (M : ℝ) / A := by
        rw [← Real.log_div hlog_n_pos.ne' hA_pos.ne']
        have hle1 : Real.log (Real.log (n : ℝ) / A) ≤ Real.log (n : ℝ) / A - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hlog_n_pos hA_pos)
        rw [hlog_n_eq] at hle1 ⊢
        have hsub : (A + Real.log (M : ℝ)) / A - 1 = Real.log (M : ℝ) / A := by
          field_simp [hA_pos.ne']
          ring
        linarith
      calc
        ‖phase k - phase n‖
          ≤ |Real.pi * Real.log (Real.log (k : ℝ)) - Real.pi * Real.log (Real.log (n : ℝ))| :=
            norm_exp_I_mul_sub_le _ _
        _ = Real.pi * (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (k : ℝ))) := by
            rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos,
              abs_of_nonpos (sub_nonpos.mpr hll_le), neg_sub]
        _ ≤ Real.pi * (Real.log (Real.log (n : ℝ)) - Real.log A) := by
            gcongr
        _ ≤ Real.pi * (Real.log (M : ℝ) / A) := by
            gcongr
    calc
      ‖∑ k ∈ Finset.Ioc m n, (phase k - phase n)‖
        ≤ ∑ k ∈ Finset.Ioc m n, ‖phase k - phase n‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Ioc m n, (Real.pi * (Real.log (M : ℝ) / A)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Ioc m n).card : ℝ) * (Real.pi * (Real.log (M : ℝ) / A)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (Real.pi * (Real.log (M : ℝ) / A)) := by
          gcongr
          rw [Nat.card_Ioc]
          exact_mod_cast Nat.sub_le n m
  have hb1 : 2 / (M : ℝ) < ε / 4 := by
    rw [div_lt_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : 8 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM_eps
    linarith
  have hb2 : Real.pi * (Real.log (M : ℝ) / A) < ε / 4 := by
    have h1 : 4 * Real.pi * Real.log (M : ℝ) < A * ε := (div_lt_iff₀ hε).mp hA_gt_C
    rw [← mul_div_assoc, div_lt_div_iff₀ hA_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hb3 : 1 / (n : ℝ) < ε / 4 := by
    have h1 : 4 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_eps
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hnum :
      ‖(∑ k ∈ Finset.Icc 2 m, (phase k - phase n)) +
        (∑ k ∈ Finset.Ioc m n, (phase k - phase n)) - phase n‖ ≤
      2 * ((n : ℝ) / (M : ℝ)) + (n : ℝ) * (Real.pi * (Real.log (M : ℝ) / A)) + 1 := by
    have hp := norm_phase n
    linarith
  have hdiv_le :
      ‖(∑ k ∈ Finset.Icc 2 m, (phase k - phase n)) +
        (∑ k ∈ Finset.Ioc m n, (phase k - phase n)) - phase n‖ / (n : ℝ) ≤
      2 / (M : ℝ) + Real.pi * (Real.log (M : ℝ) / A) + 1 / (n : ℝ) := by
    calc
      ‖(∑ k ∈ Finset.Icc 2 m, (phase k - phase n)) +
          (∑ k ∈ Finset.Ioc m n, (phase k - phase n)) - phase n‖ / (n : ℝ)
        ≤ (2 * ((n : ℝ) / (M : ℝ)) + (n : ℝ) * (Real.pi * (Real.log (M : ℝ) / A)) + 1) / (n : ℝ) :=
          div_le_div_of_nonneg_right hnum hn_pos.le
      _ = 2 / (M : ℝ) + Real.pi * (Real.log (M : ℝ) / A) + 1 / (n : ℝ) := by
          field_simp [hn_pos.ne', hM_pos.ne']
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_336959.main :=
  ⟨not_exists_tendsto_partialSum, tendsto_partialSum_div_sub_phase⟩
