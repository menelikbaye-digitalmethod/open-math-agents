import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R3
import Mathlib
open Finset Nat Real Filter

/-!
# A lower bound for Σ_{n ≤ N} (log n)^s / n

Step H3 of reduction R60.H2.R3 of Erdős 142 (reduction by @bennybuoy): for s, D > 0, eventually
D (log N)^(1 + s/2) ≤ Σ_{n ≤ N} (log n)^s / n. Elementary calculus.

Proof. Let M = ⌊√N⌋ and L = log N. For M < n ≤ N we have n ≥ M + 1 > √N, so log n ≥ L/2,
and Σ_{M < n ≤ N} 1/n ≥ log (N + 1) - log (M + 1) (`harm_lb`) ≥ L - (log 2 + L/2) ≥ L/4 once
L ≥ 4 log 2. So the sum is at least (L/2)^s L/4 = L^(s/2) · L^(s/2) L / (4 · 2^s), which is at
least D L^(1 + s/2) once L^(s/2) ≥ 4 · 2^s D.
-/

namespace OMAHarm

/-- Σ_{M < x ≤ Q} 1/x ≥ log (Q + 1) - log (M + 1). -/
theorem harm_lb (M : ℕ) : ∀ Q : ℕ, M ≤ Q →
    log ((Q : ℝ) + 1) - log ((M : ℝ) + 1)
      ≤ ∑ x ∈ Finset.Ioc M Q, ((x : ℝ))⁻¹ := by
  intro Q hQ
  induction Q, hQ using le_induction with
  | base => simp
  | succ Q hQ ih =>
    rw [sum_Ioc_succ_top hQ]
    have hq : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
    have h1 : log (((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1))
        ≤ ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) - 1 :=
      log_le_sub_one_of_pos (by positivity)
    rw [log_div (by positivity) (by positivity)] at h1
    have h2 : ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) - 1 = ((Q : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    push_cast
    linarith

end OMAHarm

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3.H3 := by
  intro s D hs hD
  have hx : Filter.Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Filter.Tendsto (fun N : ℕ => log (N : ℝ) ^ (s / 2)) atTop
      atTop := (tendsto_rpow_atTop (by positivity : 0 < s / 2)).comp hx
  filter_upwards [hpow.eventually (eventually_ge_atTop (D * 4 * 2 ^ s)),
    hx.eventually (Filter.eventually_ge_atTop (4 * Real.log 2)),
    eventually_ge_atTop 16] with N h1 h2 hN16
  obtain ⟨L, hL⟩ : ∃ L, L = log (N : ℝ) := ⟨_, rfl⟩
  rw [← hL] at h1 h2 ⊢
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 < L := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = Nat.sqrt N := ⟨_, rfl⟩
  have hM1 : M * M ≤ N := by
    rw [hM]
    exact sqrt_le N
  have hM2 : N < (M + 1) * (M + 1) := by
    rw [hM]
    exact lt_succ_sqrt N
  have hMpos : 1 ≤ M := by
    by_contra h
    have h0 : M = 0 := by omega
    rw [h0] at hM2
    omega
  have hMN : M ≤ N := by nlinarith
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hM1R : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hlow : L / 2 ≤ log ((M : ℝ) + 1) := by
    have h : (N : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by
      have h' : (N : ℝ) < ((M : ℝ) + 1) * ((M : ℝ) + 1) := by exact_mod_cast hM2
      nlinarith
    have h3 := log_le_log hNR h
    rw [Real.log_pow] at h3
    push_cast at h3
    rw [hL]
    linarith
  have hupp : Real.log ((M : ℝ) + 1) ≤ Real.log 2 + L / 2 := by
    have h : ((M : ℝ) + 1) ^ 2 ≤ 4 * N := by
      have a : (M : ℝ) * M ≤ N := by exact_mod_cast hM1
      have b : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
      nlinarith
    have h3 := log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_mul (by norm_num) hNR.ne'] at h3
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    push_cast at h3
    rw [hL]
    linarith
  have hharm := OMAHarm.harm_lb M N hMN
  have hlogN1 : L ≤ log ((N : ℝ) + 1) := by
    rw [hL]
    exact log_le_log hNR (by linarith)
  have hS : L / 4 ≤ ∑ x ∈ Finset.Ioc M N, ((x : ℝ))⁻¹ := by linarith
  have hterm : ∀ n ∈ Finset.Ioc M N,
      (L / 2) ^ s * ((n : ℝ))⁻¹ ≤ log (n : ℝ) ^ s / n := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
    have hnR : (M : ℝ) + 1 ≤ n := by exact_mod_cast hn1
    have hlogn : L / 2 ≤ log (n : ℝ) := hlow.trans (log_le_log hM1R hnR)
    have h3 := rpow_le_rpow (by positivity) hlogn hs.le
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hsub : Finset.Ioc M N ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, hn2⟩
  have hnonneg : ∀ n ∈ Finset.Icc 1 N, n ∉ Finset.Ioc M N →
      0 ≤ log (n : ℝ) ^ s / n := by
    intro n hn _
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    exact div_nonneg (rpow_nonneg (log_nonneg h3) s) (by positivity)
  have hsum : (L / 2) ^ s * (L / 4) ≤ ∑ n ∈ Finset.Icc 1 N, log (n : ℝ) ^ s / n := by
    calc (L / 2) ^ s * (L / 4) ≤ (L / 2) ^ s * ∑ x ∈ Finset.Ioc M N, ((x : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hS (rpow_nonneg (by positivity) s)
      _ = ∑ x ∈ Finset.Ioc M N, (L / 2) ^ s * ((x : ℝ))⁻¹ := by rw [mul_sum]
      _ ≤ ∑ n ∈ Finset.Ioc M N, log (n : ℝ) ^ s / n := sum_le_sum hterm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have e1 : L ^ (1 + s / 2) = L * L ^ (s / 2) := by
    rw [rpow_add hLpos, rpow_one]
  have e2 : (L / 2) ^ s = L ^ (s / 2) * L ^ (s / 2) / 2 ^ s := by
    rw [div_rpow hLpos.le (by norm_num), ← rpow_add hLpos]
    congr 2
    ring
  have h2s : (0 : ℝ) < 2 ^ s := rpow_pos_of_pos (by norm_num) s
  have hP : 0 < L ^ (s / 2) := rpow_pos_of_pos hLpos _
  have hfinal : D * L ^ (1 + s / 2) ≤ (L / 2) ^ s * (L / 4) := by
    rw [e1, e2, div_mul_eq_mul_div, le_div_iff₀ h2s]
    have h3 : D * 4 * 2 ^ s * (L * L ^ (s / 2)) ≤ L ^ (s / 2) * (L * L ^ (s / 2)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  exact hfinal.trans hsum
