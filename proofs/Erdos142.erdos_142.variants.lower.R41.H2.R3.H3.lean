import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3
import Mathlib

open Finset Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3.H3 := fun s hs => by
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  refine ⟨1 / (4 * 2 ^ s), by positivity, ?_⟩
  have hx : Filter.Tendsto (fun N : ℕ => log (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (Filter.eventually_ge_atTop (4 * log 2)),
    Filter.eventually_ge_atTop 16] with N h2 hN16
  set L := log (N : ℝ)
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hLpos : 0 < L := by linarith
  set M := Nat.sqrt N
  have hM1 : M * M ≤ N := Nat.sqrt_le N
  have hM2 : N < (M + 1) * (M + 1) := Nat.lt_succ_sqrt N
  have hMpos : 1 ≤ M := by rcases M with _ | M <;> omega
  have hMN : M ≤ N := by nlinarith
  have hNR : (0 : ℝ) < N := by positivity
  have hlow : L / 2 ≤ log ((M : ℝ) + 1) := by
    have h : (N : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by exact_mod_cast (by nlinarith : N ≤ (M + 1) ^ 2)
    have h3 := log_le_log hNR h; rw [log_pow] at h3; push_cast at h3; linarith
  have hupp : log ((M : ℝ) + 1) ≤ log 2 + L / 2 := by
    have h : ((M : ℝ) + 1) ^ 2 ≤ 4 * N := by exact_mod_cast (by nlinarith : (M + 1) ^ 2 ≤ 4 * N)
    have h3 := log_le_log (by positivity) h
    rw [log_pow, log_mul (by norm_num) hNR.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at h3
    push_cast at h3; linarith
  have hharm : ∀ Q, M ≤ Q → log ((Q : ℝ) + 1) - log ((M : ℝ) + 1) ≤ ∑ x ∈ Ioc M Q, ((x : ℝ))⁻¹ := fun Q hQ => by
    induction Q, hQ using Nat.le_induction with
    | base => simp
    | succ Q hQ ih =>
      rw [sum_Ioc_succ_top hQ]
      have h1 := log_le_sub_one_of_pos (show (0 : ℝ) < ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) by positivity)
      rw [log_div (by positivity) (by positivity)] at h1
      have h2 : ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) - 1 = ((Q : ℝ) + 1)⁻¹ := by field_simp; ring
      push_cast; linarith
  have hS : L / 4 ≤ ∑ x ∈ Ioc M N, ((x : ℝ))⁻¹ := by
    linarith [hharm N hMN, log_le_log hNR (show (N : ℝ) ≤ N + 1 by linarith)]
  have hsum : (L / 2) ^ s * (L / 4) ≤ ∑ n ∈ Icc 1 N, log (n : ℝ) ^ s / n :=
    calc (L / 2) ^ s * (L / 4) ≤ (L / 2) ^ s * ∑ x ∈ Ioc M N, ((x : ℝ))⁻¹ := by gcongr
      _ = ∑ x ∈ Ioc M N, (L / 2) ^ s * ((x : ℝ))⁻¹ := mul_sum _ _ _
      _ ≤ ∑ n ∈ Ioc M N, log (n : ℝ) ^ s / n := sum_le_sum fun n hn => by
          obtain ⟨hn1, _⟩ := mem_Ioc.mp hn
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity)
            (hlow.trans (log_le_log (by positivity) (by exact_mod_cast hn1))) hs.le) (by positivity)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun n hn => mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega, (mem_Ioc.mp hn).2⟩)
          fun n hn _ => div_nonneg (rpow_nonneg (log_nonneg (by exact_mod_cast (mem_Icc.mp hn).1)) s) (by positivity)
  have e3 : 1 / (4 * 2 ^ s) * L ^ (1 + s) = (L / 2) ^ s * (L / 4) := by
    rw [rpow_add hLpos, rpow_one, div_rpow hLpos.le (by norm_num)]; field_simp
  linarith
