import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H1_R1

-- Proof of ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R2.H1.R1.H1
-- Credit: @Oceanswave

/-!
Proves `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R2.H1.R1.H1`: lifts the
perfect-square integer-bound sparsification (`N = t^2`) to `Filter.Tendsto` via `|S(N) - S(t^2)| ≤ 2t`.
-/

open Filter Topology
open OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2
  (abs_term_le_one abs_sum_Icc_sub_le)

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H1_R1.H1 := by
  intro hsq k hk3 hkodd g hgmono hgpos
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = 2 * r + 3 := by
    obtain ⟨s, hs⟩ := hkodd
    exact ⟨s - 1, by omega⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt hε
  set M : ℕ := m + 1
  have hM_inv : (1 : ℝ) / (M : ℝ) < ε := by
    simpa [M] using hm_lt
  obtain ⟨T, hT⟩ := hsq r g hgmono hgpos (2 * M) (by omega)
  refine ⟨(max T (4 * M)) ^ 2 + 1, fun N hN => ?_⟩
  let t : ℕ := Nat.sqrt N
  have hmax_le_t : max T (4 * M) ≤ t := by
    apply Nat.le_sqrt.mpr
    have hsq_le : (max T (4 * M)) ^ 2 ≤ N := by omega
    simpa [sq] using hsq_le
  have htT : T ≤ t := le_trans (le_max_left T (4 * M)) hmax_le_t
  have ht4M : 4 * M ≤ t := le_trans (le_max_right T (4 * M)) hmax_le_t
  have htsq_le : t ^ 2 ≤ N := Nat.sqrt_le' N
  have hN_lt : N < (t + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have hdiff_le : N - t ^ 2 ≤ 2 * t := by
    have : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
    omega
  let a : ℕ → ℝ := fun n =>
    (ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin (2 * r + 3), (ArithmeticFunction.liouville (n + g i) : ℝ)
  have hsub := abs_sum_Icc_sub_le a (abs_term_le_one g) (t ^ 2) (N - t ^ 2)
  rw [Nat.add_sub_cancel' htsq_le] at hsub
  have hsub_le : |∑ n ∈ Finset.Icc 1 N, a n - ∑ n ∈ Finset.Icc 1 (t ^ 2), a n| ≤
      2 * (t : ℝ) := by
    have hcast : ((N - t ^ 2 : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hdiff_le
    exact le_trans hsub hcast
  have hbase_int := hT t htT
  have hbase_real : (2 * M : ℝ) * |∑ n ∈ Finset.Icc 1 (t ^ 2), a n| ≤ (t ^ 2 : ℝ) := by
    have hcast : (((2 * M : ℕ) : ℤ) : ℝ) *
        |((∑ n ∈ Finset.Icc 1 (t ^ 2),
          ArithmeticFunction.liouville n *
            ∏ i : Fin (2 * r + 3), ArithmeticFunction.liouville (n + g i) : ℤ) : ℝ)| ≤
        (((t ^ 2 : ℕ) : ℤ) : ℝ) := by
      have h : (((2 * M : ℕ) : ℤ) * |∑ n ∈ Finset.Icc 1 (t ^ 2),
          ArithmeticFunction.liouville n *
            ∏ i : Fin (2 * r + 3), ArithmeticFunction.liouville (n + g i)| : ℝ) ≤
          (((t ^ 2 : ℕ) : ℤ) : ℝ) := by
        exact_mod_cast hbase_int
      simpa only [Int.cast_mul, Int.cast_abs] using h
    have hsum_cast : ((∑ n ∈ Finset.Icc 1 (t ^ 2),
        ArithmeticFunction.liouville n *
          ∏ i : Fin (2 * r + 3), ArithmeticFunction.liouville (n + g i) : ℤ) : ℝ) =
        ∑ n ∈ Finset.Icc 1 (t ^ 2), a n := by
      simp only [a, Int.cast_sum, Int.cast_mul, Int.cast_prod]
    rw [hsum_cast] at hcast
    push_cast at hcast ⊢
    exact hcast
  have htri : |∑ n ∈ Finset.Icc 1 N, a n| ≤
      |∑ n ∈ Finset.Icc 1 (t ^ 2), a n| + 2 * (t : ℝ) := by
    have h1 := abs_add_le (∑ n ∈ Finset.Icc 1 (t ^ 2), a n)
      (∑ n ∈ Finset.Icc 1 N, a n - ∑ n ∈ Finset.Icc 1 (t ^ 2), a n)
    rw [add_sub_cancel] at h1
    linarith
  have hM_mul : (M : ℝ) * |∑ n ∈ Finset.Icc 1 N, a n| ≤ (N : ℝ) := by
    have h4Mt : (4 : ℝ) * (M : ℝ) * (t : ℝ) ≤ (t : ℝ) ^ 2 := by
      have h1 : (4 * M : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4M
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      nlinarith
    have htsq_N : (t : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast htsq_le
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := by omega
    exact_mod_cast this
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hNpos]
  have hle_inv : |∑ n ∈ Finset.Icc 1 N, a n| / (N : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by
    rw [div_le_div_iff₀ hNpos hMpos]
    linarith
  exact lt_of_le_of_lt hle_inv hM_inv
