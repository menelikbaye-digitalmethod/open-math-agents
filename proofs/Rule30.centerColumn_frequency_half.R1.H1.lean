import OMAReductions.R_Rule30_centerColumn_frequency_half_R1
open Finset

-- Credit: @Oceanswave

/-!
Proves `Rule30.centerColumn_frequency_half.R1.H1`: proves the integer identity
`∑ t < N, (±1) = 2 * count(N) - N` by induction on `N`, rewrites `Set.partialDensity` using
`Set.ncard_coe_finset` on `range N`, and converts the integer discrepancy bound
`k * |D(N)| ≤ N` into `Tendsto ... atTop (𝓝 (1 / 2))` via `Metric.tendsto_atTop`.
-/

open Filter Topology

private lemma rademacher_eq_two_mul_count_sub (N : ℕ) :
    (∑ t ∈ range N, if Rule30.centerColumn t then (1 : ℤ) else -1) =
      2 * (((range N).filter (fun t => Rule30.centerColumn t = true)).card : ℤ) -
        (N : ℤ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, range_add_one, filter_insert]
    cases hb : Rule30.centerColumn n with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast
      ring
    | true =>
      have hnotmem : n ∉ (range n).filter (fun t => Rule30.centerColumn t = true) :=
        fun hm => notMem_range_self (mem_filter.mp hm).1
      simp only [↓reduceIte, card_insert_of_notMem hnotmem]
      push_cast
      ring

theorem OMA.solution : OMA.R_Rule30_centerColumn_frequency_half_R1.H1 := by
  intro h2
  change Tendsto (fun N : ℕ =>
    ((({t : ℕ | Rule30.centerColumn t} ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) /
      ((Set.univ ∩ Set.Iio N).ncard : ℝ)) atTop (𝓝 (1 / 2))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h2 (m + 1) (Nat.succ_pos m)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left N₀ 1) hN
  have hnum_set : (({t : ℕ | Rule30.centerColumn t} ∩ Set.univ) ∩ Set.Iio N) =
      (((range N).filter (fun t => Rule30.centerColumn t = true) : Finset ℕ) : Set ℕ) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true, Set.mem_Iio,
      mem_coe, mem_filter, mem_range]
    exact and_comm
  have hden_set : (Set.univ ∩ Set.Iio N : Set ℕ) = ((range N : Finset ℕ) : Set ℕ) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_Iio, mem_coe,
      mem_range]
  rw [hnum_set, hden_set, Set.ncard_coe_finset, Set.ncard_coe_finset, card_range,
    Real.dist_eq]
  set c : ℕ := ((range N).filter (fun t => Rule30.centerColumn t = true)).card
  set D : ℤ := ∑ t ∈ range N, if Rule30.centerColumn t then (1 : ℤ) else -1
  have hD_real : (D : ℝ) = 2 * (c : ℝ) - (N : ℝ) := by
    exact_mod_cast rademacher_eq_two_mul_count_sub N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff : (c : ℝ) / (N : ℝ) - 1 / 2 = (D : ℝ) / (2 * (N : ℝ)) := by
    field_simp
    linarith
  rw [hdiff, abs_div, abs_of_pos (show (0 : ℝ) < 2 * (N : ℝ) by positivity)]
  have hbound : ((m : ℝ) + 1) * |(D : ℝ)| ≤ (N : ℝ) := by
    have hcast : ((((m + 1 : ℕ) : ℤ) * |D| : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
      exact_mod_cast hN₀ N hN0
    push_cast at hcast
    exact hcast
  have hle : |(D : ℝ)| / (2 * (N : ℝ)) ≤ 1 / ((m : ℝ) + 1) := by
    rw [div_le_div_iff₀ (show (0 : ℝ) < 2 * (N : ℝ) by positivity)
      (show (0 : ℝ) < (m : ℝ) + 1 by positivity)]
    linarith
  exact hle.trans_lt hm
