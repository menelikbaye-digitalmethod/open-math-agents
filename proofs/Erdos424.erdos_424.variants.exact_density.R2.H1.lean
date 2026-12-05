import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R2
import Mathlib

-- Step Erdos424.erdos_424.variants.exact_density.R2.H1: hypothesis H1 of reduction Erdos424.erdos_424.variants.exact_density.R2
-- Credit: @muhuuh
-- The integer Cauchy core makes c(n)/n converge to some l (|c(n)/n - c(N)/N| ≤ 1/M for n ≥ N); n ≤ K·c(n)
-- eventually gives l ≥ 1/K > 0; the partial density relative to ℕ is c(n)/n.
-- (Same Cauchy lemma as our proof of Erdos1074.erdos_1074.parts.i.R2.H1.)

open Filter
open scoped Topology

namespace OMA.B1Erdos424

theorem cauchy_density (c : ℕ → ℕ)
    (h : ∀ M : ℕ, 0 < M → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      (M : ℤ) * |(c N : ℤ) * n - (c n : ℤ) * N| ≤ (N : ℤ) * n) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => (c n : ℝ) / n) atTop (𝓝 l) := by
  have hcs : CauchySeq (fun n : ℕ => (c n : ℝ) / n) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    have hM0 : (0 : ℝ) < M := lt_trans (one_div_pos.mpr hε) hM
    have hMpos : 0 < M := by exact_mod_cast hM0
    have hMε : 1 / (M : ℝ) < ε := by
      rw [div_lt_iff₀ hM0]
      have := (div_lt_iff₀ hε).mp hM
      linarith
    obtain ⟨N, hN0, hN⟩ := h M hMpos
    refine ⟨N, fun n hn => ?_⟩
    have hnpos : 0 < n := lt_of_lt_of_le hN0 hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
    have keyR : (M : ℝ) * |(c N : ℝ) * n - (c n : ℝ) * N| ≤ (N : ℝ) * n := by
      have := (Int.cast_le (R := ℝ)).mpr (hN n hn)
      push_cast at this
      exact this
    have hle : dist ((c n : ℝ) / n) ((c N : ℝ) / N) ≤ 1 / (M : ℝ) := by
      rw [Real.dist_eq, div_sub_div _ _ hnR.ne' hNR.ne', abs_div, abs_of_pos (mul_pos hnR hNR),
        div_le_div_iff₀ (mul_pos hnR hNR) hM0]
      have e : |(c n : ℝ) * N - n * c N| = |(c N : ℝ) * n - (c n : ℝ) * N| := by
        rw [abs_sub_comm]
        congr 1
        ring
      rw [e]
      linarith
    exact lt_of_le_of_lt hle hMε
  exact cauchySeq_tendsto_of_complete hcs

end OMA.B1Erdos424

theorem OMA.solution : OMA.R_Erdos424_erdos_424_variants_exact_density_R2.H1 := by
  rintro ⟨hC, K, hK, N₁, hN₁⟩
  obtain ⟨l, hl⟩ := OMA.B1Erdos424.cauchy_density _ hC
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hlow : 1 / (K : ℝ) ≤ l := by
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop (max N₁ 1)] with n hn
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 : (n : ℝ) ≤ (K : ℝ) * ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℝ) := by
      exact_mod_cast hN₁ n (le_of_max_le_left hn)
    rw [div_le_div_iff₀ hKR hnR]
    linarith
  refine ⟨l, lt_of_lt_of_le (one_div_pos.mpr hKR) hlow, ?_⟩
  have hI : ∀ n : ℕ, (Set.Iio n : Set ℕ).ncard = n := by
    intro n
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  unfold Set.HasDensity
  refine Tendsto.congr (fun b => ?_) hl
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hI]
