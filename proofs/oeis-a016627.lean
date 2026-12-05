import OMAStatements.S_oeis_a016627
import Mathlib

/-!
# A016627: `log 4 = ∑_{k ≥ 1} A191907(4, k) / k`

Here `A191907(4, k) = -3` if `4 ∣ k` and `1` otherwise. Since `-3 / k = 1 / k - 4 / k` and
`4 / (4 j) = 1 / j`, the partial sum up to `N` telescopes to `H_N - H_{⌊N/4⌋}` (`partial_sum`).
Write this as `(H_N - log N) - (H_{⌊N/4⌋} - log ⌊N/4⌋) + log (N / ⌊N/4⌋)`. The first two terms
both tend to the Euler–Mascheroni constant (`Real.tendsto_harmonic_sub_log`). In the last term,
`N / ⌊N/4⌋` lies between `4` and `4 + 4 / ⌊N/4⌋`, so it tends to `4`.
-/

namespace OMA.P016627

open OMA.S_oeis_a016627 Filter Topology

lemma partial_sum (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (T 4 k : ℝ) / k = (harmonic N : ℝ) - harmonic (N / 4) := by
  induction N with
  | zero => simp [harmonic]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ]
    by_cases h : 4 ∣ N + 1
    · have hdiv : (N + 1) / 4 = N / 4 + 1 := by omega
      have hq : ((N : ℝ) + 1) = 4 * (((N / 4 : ℕ) : ℝ) + 1) := by
        have : N + 1 = 4 * (N / 4 + 1) := by omega
        exact_mod_cast this
      rw [hdiv, harmonic_succ]
      simp only [T, h, if_true]
      push_cast
      rw [hq]
      have hpos : ((N / 4 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · have hdiv : (N + 1) / 4 = N / 4 := by omega
      rw [hdiv]
      simp only [T, h, if_false]
      push_cast
      ring

lemma tendsto_div4 : Tendsto (fun N : ℕ => N / 4) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨4 * b, fun N hN => by omega⟩

lemma tendsto_ratio :
    Tendsto (fun N : ℕ => (N : ℝ) / ((N / 4 : ℕ) : ℝ)) atTop (𝓝 4) := by
  have hup : Tendsto (fun N : ℕ => (4 : ℝ) + 4 / ((N / 4 : ℕ) : ℝ)) atTop (𝓝 4) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).comp tendsto_div4
    simpa using tendsto_const_nhds.add this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with N hN
    have hq : (0 : ℝ) < ((N / 4 : ℕ) : ℝ) := by
      have : 0 < N / 4 := by omega
      exact_mod_cast this
    rw [le_div_iff₀ hq]
    have : 4 * (N / 4) ≤ N := by omega
    have h' : ((4 * (N / 4) : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    push_cast at h'
    linarith
  · filter_upwards [eventually_ge_atTop 4] with N hN
    have hq : (0 : ℝ) < ((N / 4 : ℕ) : ℝ) := by
      have : 0 < N / 4 := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hq, add_mul, div_mul_cancel₀ _ hq.ne']
    have : N ≤ 4 * (N / 4) + 4 := by omega
    have h' : (N : ℝ) ≤ ((4 * (N / 4) + 4 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    linarith

theorem main' :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (T 4 k : ℝ) / k) atTop (𝓝 (Real.log 4)) := by
  have hA := Real.tendsto_harmonic_sub_log
  have hB := Real.tendsto_harmonic_sub_log.comp tendsto_div4
  have hC : Tendsto (fun N : ℕ => Real.log ((N : ℝ) / ((N / 4 : ℕ) : ℝ))) atTop
      (𝓝 (Real.log 4)) :=
    ((Real.continuousAt_log (by norm_num)).tendsto).comp tendsto_ratio
  have hsum := (hA.sub hB).add hC
  rw [sub_self, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with N hN
  have hq : ((N / 4 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < N / 4 := by omega
    positivity
  have hN0 : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  rw [partial_sum, Function.comp_apply, Real.log_div hN0 hq]
  ring

end OMA.P016627

theorem OMA.solution : type_of% @OMA.S_oeis_a016627.main := OMA.P016627.main'
