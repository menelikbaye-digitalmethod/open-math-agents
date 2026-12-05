import OMAReductions.R_Erdos940_erdos_940_variants_three_cubes_R1
import Mathlib

/-!
A sum of at most three cubes is a ^ 3 + b ^ 3 + c ^ 3 with a ≤ b ≤ c (sort the multiset and pad
with zeros), so the counting function of the set is bounded by the filtered count; a counting
function that is eventually at most N / M for every M gives density zero.
-/

namespace DensityBridge

open Filter Topology

/-- A set whose counting function is eventually at most `N / M` for every `M` has density zero. -/
theorem hasDensity_zero_of_count (T : Set ℕ) (c : ℕ → ℕ)
    (hc : ∀ N, (T ∩ Set.Iio N).ncard ≤ c N)
    (h : ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀, M * c N ≤ N) : T.HasDensity 0 := by
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM1 : 1 ≤ M := by exact_mod_cast hM0
  obtain ⟨N₀, hN₀⟩ := h M hM1
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hle := hN₀ N (le_trans (le_max_left _ _) hN)
  have hcount : ((T ∩ Set.Iio N).ncard : ℝ) * M ≤ N := by
    have h1 : (T ∩ Set.Iio N).ncard * M ≤ N := by linarith [Nat.mul_le_mul_right M (hc N)]
    exact_mod_cast h1
  have hden : (Set.univ ∩ Set.Iio N : Set ℕ).ncard = N := by
    rw [Set.univ_inter, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  rw [Real.dist_eq, sub_zero]
  show |((T ∩ Set.univ ∩ Set.Iio N).ncard : ℝ) / ((Set.univ ∩ Set.Iio N : Set ℕ).ncard : ℝ)| < ε
  rw [hden, Set.inter_univ, abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
  have h2 : 1 < ε * M := by linarith [(div_lt_iff₀ hε).mp hM]
  nlinarith [mul_le_mul_of_nonneg_left hcount hε.le, Nat.cast_nonneg (α := ℝ) (T ∩ Set.Iio N).ncard]

end DensityBridge

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_three_cubes_R1.H1 := by
  intro h
  refine DensityBridge.hasDensity_zero_of_count _ _ (fun N => ?_) h
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  rintro n ⟨⟨S, hS, rfl⟩, hn⟩
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
  refine ⟨hn, ?_⟩
  have hsort := Multiset.sort_eq S (· ≤ ·)
  have hsorted := Multiset.pairwise_sort S (· ≤ ·)
  have hlen : (S.sort (· ≤ ·)).length ≤ 3 := by simpa using hS
  rw [← hsort]
  generalize S.sort (· ≤ ·) = l at hsorted hlen
  match l, hsorted, hlen with
  | [], _, _ => exact ⟨0, 0, 0, le_rfl, le_rfl, by simp⟩
  | [x], _, _ => exact ⟨0, 0, x, le_rfl, Nat.zero_le _, by simp⟩
  | [x, y], hs, _ =>
    have hxy : x ≤ y := by simpa using hs
    exact ⟨0, x, y, Nat.zero_le _, hxy, by simp⟩
  | [x, y, z], hs, _ =>
    have h3 : (x ≤ y ∧ x ≤ z) ∧ y ≤ z := by simpa using hs
    exact ⟨x, y, z, h3.1.1, h3.2, by simp [add_assoc]⟩
  | _ :: _ :: _ :: _ :: _, _, hl =>
    simp at hl <;> omega
