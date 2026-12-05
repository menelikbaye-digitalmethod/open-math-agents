import OMAStatements.S_mo_492886
import Mathlib

-- Disproof: the second difference is g (n + 2) <= p (n + 3), and Chebyshev's bounds give
-- p k <= (sqrt k + 100) ^ 3, so T is bounded near s = 3 while (s - 3) zeta (s - 2) tends to 1;
-- hence H 3 = 0. Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_492886
open OMA.S_mo_492886 Filter Topology

lemma D2S2_eq (n : ℕ) : D2S2 n = g (n + 2) := by
  have h1 : ∀ m, S2 (m + 1) = S2 m + S1 (m + 1) := fun m => by
    simp only [S2]
    rw [Finset.sum_Icc_succ_top (by omega)]
  have h2 : ∀ m, S1 (m + 1) = S1 m + g (m + 1) := fun m => by
    simp only [S1]
    rw [Finset.sum_Icc_succ_top (by omega)]
  have e1 : S2 (n + 2) = S2 (n + 1) + S1 (n + 2) := h1 (n + 1)
  have e2 : S2 (n + 1) = S2 n + S1 (n + 1) := h1 n
  have e3 : S1 (n + 2) = S1 (n + 1) + g (n + 2) := h2 (n + 1)
  simp only [D2S2]
  rw [e1, e2, e3]
  ring

lemma g_bounds (n : ℕ) : 0 ≤ g (n + 2) ∧ g (n + 2) ≤ (Nat.nth Nat.Prime (n + 2) : ℤ) := by
  have hm : Nat.nth Nat.Prime (n + 1) ≤ Nat.nth Nat.Prime (n + 2) :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
  simp only [g, p]
  have e1 : n + 2 + 1 - 1 = n + 2 := by omega
  have e2 : n + 2 - 1 = n + 1 := by omega
  rw [e1, e2]
  constructor <;> omega

lemma pi_cube (j : ℕ) (hj : 100 ≤ j) : j ^ 2 < Nat.primeCounting (j ^ 3) := by
  by_contra h
  push Not at h
  have hx : (100 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 := Chebyshev.psi_le_primeCounting_mul_log (j ^ 3)
  have h2 := Chebyshev.psi_ge (j ^ 3)
  have hpi : ((Nat.primeCounting (j ^ 3) : ℕ) : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast h
  set L := Real.log (j : ℝ) with hL
  have hlogN : Real.log (((j ^ 3 : ℕ) : ℝ)) = 3 * L := by
    push_cast
    rw [Real.log_pow]
    push_cast
    rw [hL]
  have hLpos : 0 ≤ L := Real.log_nonneg (by linarith)
  have hN1 : Real.log (((j ^ 3 : ℕ) : ℝ) + 1) ≤ Real.log 2 + 3 * L := by
    have hle : ((j ^ 3 : ℕ) : ℝ) + 1 ≤ 2 * ((j ^ 3 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    calc _ ≤ Real.log (2 * ((j ^ 3 : ℕ) : ℝ)) := Real.log_le_log (by positivity) hle
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), hlogN]
  have hsq : L ≤ 2 * Real.sqrt j := by
    have h3 : Real.log (Real.sqrt j) ≤ Real.sqrt j - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
    rw [Real.log_sqrt (by linarith)] at h3
    linarith
  set t := Real.sqrt (j : ℝ) with ht
  have ht2 : t ^ 2 = (j : ℝ) := Real.sq_sqrt (by linarith)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht10 : 10 ≤ t := by nlinarith
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  rw [hlogN] at h1
  have hA : ((Nat.primeCounting (j ^ 3) : ℕ) : ℝ) * (3 * L) ≤ (j : ℝ) ^ 2 * (3 * L) :=
    mul_le_mul_of_nonneg_right hpi (by positivity)
  have hB : ((j ^ 3 : ℕ) : ℝ) = t ^ 6 := by push_cast; rw [← ht2]; ring
  rw [hB] at h1 h2 hN1
  have hj2 : (j : ℝ) ^ 2 = t ^ 4 := by rw [← ht2]; ring
  rw [hj2] at hA
  have hC : (t ^ 4 + 1) * L ≤ (t ^ 4 + 1) * (2 * t) := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hmain : t ^ 6 * Real.log 2 ≤ Real.log 2 + 6 * t ^ 5 + 6 * t := by nlinarith
  have h5 : 10 * t ^ 5 ≤ t ^ 6 := by
    have : 0 ≤ t ^ 5 := by positivity
    nlinarith
  have h6 : 10 ≤ t ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) ht10 5]
  nlinarith

lemma nth_prime_le (k : ℕ) : Nat.nth Nat.Prime k ≤ (Nat.sqrt k + 100) ^ 3 := by
  have hk : k < (Nat.sqrt k + 100) ^ 2 :=
    lt_of_lt_of_le (Nat.lt_succ_sqrt' k) (Nat.pow_le_pow_left (by omega) 2)
  have h1 : Nat.nth Nat.Prime ((Nat.sqrt k + 100) ^ 2) < (Nat.sqrt k + 100) ^ 3 + 1 := by
    apply Nat.nth_lt_of_lt_count
    simpa [Nat.primeCounting, Nat.primeCounting'] using pi_cube (Nat.sqrt k + 100) (by omega)
  have h2 : Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime ((Nat.sqrt k + 100) ^ 2) :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime hk.le
  omega

lemma D2_bound (n : ℕ) (hn : n ≠ 0) :
    ‖(D2S2 n : ℂ)‖ ≤ 102 ^ 3 * (n : ℝ) ^ ((5 / 2 : ℝ) - 1) := by
  obtain ⟨hg0, hg1⟩ := g_bounds n
  have hP := nth_prime_le (n + 2)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [D2S2_eq, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hg0)]
  have hrp : (n : ℝ) ^ ((5 / 2 : ℝ) - 1) = n * Real.sqrt n := by
    rw [show (5 / 2 : ℝ) - 1 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hrp]
  set b := Real.sqrt (n : ℝ) with hb
  have hb2 : b ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hb1 : 1 ≤ b := by rw [hb]; exact Real.one_le_sqrt.mpr hn1
  set a : ℝ := ((Nat.sqrt (n + 2) : ℕ) : ℝ) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha2 : a ^ 2 ≤ (n : ℝ) + 2 := by
    have := Nat.sqrt_le' (n + 2)
    rw [ha]
    exact_mod_cast this
  have hab : a ≤ 2 * b := by nlinarith
  have hcube : (a + 100) ^ 3 ≤ (102 * b) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hP' : ((Nat.nth Nat.Prime (n + 2) : ℕ) : ℝ) ≤ (a + 100) ^ 3 := by
    rw [ha]
    exact_mod_cast hP
  have hg1' : ((g (n + 2) : ℤ) : ℝ) ≤ ((Nat.nth Nat.Prime (n + 2) : ℕ) : ℝ) := by exact_mod_cast hg1
  calc ((g (n + 2) : ℤ) : ℝ) ≤ (102 * b) ^ 3 := by linarith
    _ = 102 ^ 3 * (n * b) := by rw [← hb2]; ring

theorem solution : ¬ (∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {s : ℂ | 3 / 2 < s.re} ∧
    (∀ s : ℂ, 3 / 2 < s.re → H s ≠ 0) ∧
    ∀ s : ℂ, 3 < s.re → T s = riemannZeta (s - 2) * H s) := by
  rintro ⟨H, hH, hH0, hT⟩
  set f : ℕ → ℂ := fun n => (D2S2 n : ℂ) with hf
  have hsum : LSeriesSummable f 3 :=
    LSeriesSummable_of_le_const_mul_rpow (x := 5 / 2) (by norm_num) ⟨102 ^ 3, fun n hn => D2_bound n hn⟩
  have hnorm : Summable (fun n => ‖LSeries.term f 3 n‖) := summable_norm_iff.mpr hsum
  set M := ∑' n, ‖LSeries.term f 3 n‖ with hM
  have hbound : ∀ s : ℂ, 3 ≤ s.re → ‖T s‖ ≤ M := fun s hs => by
    show ‖∑' n, LSeries.term f s n‖ ≤ M
    exact tsum_of_norm_bounded hnorm.hasSum
      (fun n => LSeries.norm_term_le_of_re_le_re f (by simpa using hs) n)
  have hz : Tendsto (fun ε : ℝ => (ε : ℂ) * riemannZeta (1 + ε)) (𝓝[>] 0) (𝓝 1) := by
    have hmap : Tendsto (fun ε : ℝ => (1 + (ε : ℂ))) (𝓝[>] 0) (𝓝[≠] 1) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : Continuous (fun ε : ℝ => (1 + (ε : ℂ))) := by fun_prop
        have := hc.tendsto 0
        simp only [Complex.ofReal_zero, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
        exact ne_of_gt hε
    refine (riemannZeta_residue_one.comp hmap).congr (fun ε => ?_)
    simp only [Function.comp, add_sub_cancel_left]
  have hHc : Tendsto (fun ε : ℝ => H (3 + ε)) (𝓝[>] 0) (𝓝 (H 3)) := by
    have hc : ContinuousAt H 3 := (hH 3 (by norm_num)).continuousAt
    have h3 : Tendsto (fun ε : ℝ => (3 + (ε : ℂ))) (𝓝[>] 0) (𝓝 3) := by
      have hc3 : Continuous (fun ε : ℝ => (3 + (ε : ℂ))) := by fun_prop
      have := hc3.tendsto 0
      simp only [Complex.ofReal_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp h3
  have hlim1 : Tendsto (fun ε : ℝ => (ε : ℂ) * T (3 + ε)) (𝓝[>] 0) (𝓝 (1 * H 3)) := by
    refine (hz.mul hHc).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hre : 3 < ((3 : ℂ) + ε).re := by simp; exact hε
    rw [hT _ hre, show (3 : ℂ) + ε - 2 = 1 + ε by ring]
    ring
  have hlim0 : Tendsto (fun ε : ℝ => (ε : ℂ) * T (3 + ε)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun ε => ε * M)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0 : ℝ) < ε := hε
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε']
      gcongr
      exact hbound _ (by simp; linarith)
    · have : Tendsto (fun ε : ℝ => ε * M) (𝓝 0) (𝓝 (0 * M)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique hlim1 hlim0
  rw [one_mul] at heq
  exact hH0 3 (by norm_num) heq

end OMA.P_mo_492886

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492886.main) := OMA.P_mo_492886.solution
