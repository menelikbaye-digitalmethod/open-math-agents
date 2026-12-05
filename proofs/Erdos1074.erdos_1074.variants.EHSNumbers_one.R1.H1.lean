import OMAReductions.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R1
import Mathlib

-- Step Erdos1074.erdos_1074.variants.EHSNumbers_one.R1.H1: hypothesis H1 of reduction Erdos1074.erdos_1074.variants.EHSNumbers_one.R1
-- Credit: @muhuuh
-- c(n) ≤ n gives the upper side; for a < 1 pick M > 1/(1-a), then M(n - c(n)) ≤ n gives c(n)/n > a.
-- The partial density relative to ℕ is exactly c(n)/n.

open Filter
open scoped Topology

namespace OMA.B1Erdos1074

theorem bridge (c : ℕ → ℕ) (hc : ∀ N, c N ≤ N)
    (h : ∀ M : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, M * N ≤ M * c N + N) :
    Tendsto (fun N => (c N : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨M, hM⟩ := exists_nat_gt (1 / (1 - a))
    obtain ⟨N₀, hN₀⟩ := h M
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
    have hNN : N₀ ≤ N := le_of_max_le_left hN
    have hN1 : 1 ≤ N := le_of_max_le_right hN
    have hcast : (M : ℝ) * N ≤ M * (c N : ℝ) + N := by exact_mod_cast hN₀ N hNN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have h1a : 0 < 1 - a := by linarith
    have hMa : 1 < (M : ℝ) * (1 - a) := by
      rw [div_lt_iff₀ h1a] at hM
      linarith
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hMpos : (0 : ℝ) < M := by
      rcases hM0.lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0] at hMa
        norm_num at hMa
    rw [lt_div_iff₀ hNpos]
    nlinarith [mul_lt_mul_of_pos_right hMa hNpos]
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hle : (c N : ℝ) ≤ N := by exact_mod_cast hc N
    rw [div_lt_iff₀ hNpos]
    nlinarith

end OMA.B1Erdos1074

theorem OMA.solution : OMA.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R1.H1 := by
  intro h
  have hI : ∀ n : ℕ, (Set.Iio n : Set ℕ).ncard = n := by
    intro n
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have hc : ∀ n : ℕ, (Erdos1074.EHSNumbers ∩ Set.Iio n).ncard ≤ n := by
    intro n
    calc (Erdos1074.EHSNumbers ∩ Set.Iio n).ncard ≤ (Set.Iio n : Set ℕ).ncard :=
          Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio n)
      _ = n := hI n
  have hb := OMA.B1Erdos1074.bridge (fun n => (Erdos1074.EHSNumbers ∩ Set.Iio n).ncard) hc h
  unfold Set.HasDensity
  refine Tendsto.congr (fun b => ?_) hb
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hI]
