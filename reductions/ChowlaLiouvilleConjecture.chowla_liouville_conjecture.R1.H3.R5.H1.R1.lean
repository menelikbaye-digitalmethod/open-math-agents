import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5

-- Credit: @Oceanswave

/-!
# Matomäki–Radziwiłł Short-Interval `L¹` Averaging Reduction for Even-Order Chowla

`ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R5.H1` states the even-order
(`k + 1 ≥ 4`, `k ≥ 3` odd) Cesàro Chowla conjecture for the Liouville function:
`(1 / N) ∑_{n=1}^N λ(n) ∏_{i < k} λ(n + g i) → 0`.

For any bounded sequence `a : ℕ → ℝ` (`|a n| ≤ 1`), averaging over short shifts `1 ≤ h ≤ H`
perturbs the Cesàro mean by at most `2 H / N` (the Matomäki–Radziwiłł–Tao short-interval
averaging step). By the triangle inequality, long-range cancellation of the Cesàro mean reduces
to average cancellation over short intervals of length `H`:
* `H1`: **Bounded-Sequence Short-Interval Averaging Inequality**: for every `a : ℕ → ℝ` with
  `∀ n, |a n| ≤ 1` and all `H ≥ 1`, `N ≥ 1`,
  `|(1 / N) ∑_{n=1}^N a n - (1 / N) ∑_{n=1}^N ((1 / H) ∑_{h=1}^H a (n + h))| ≤ 2 H / N`.
* `H2`: **Short-Interval `L¹` Cancellation for Even-Order Liouville Correlations**: for every
  odd `k ≥ 3`, strictly monotone positive `g : Fin k → ℕ`, and `ε > 0`, there exist `H ≥ 1`
  and `N₀` such that `(1 / N) ∑_{n=1}^N |(1 / H) ∑_{h=1}^H λ(n + h) ∏_i λ(n + h + g i)| ≤ ε`
  for all `N ≥ N₀`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H1_R1

/-- Bounded-sequence short-interval averaging inequality: replacing a Cesàro average of length `N`
by the Cesàro average of its short-interval averages of length `H` incurs error at most `2 H / N`. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℝ), (∀ n : ℕ, |a n| ≤ 1) → ∀ H N : ℕ, 1 ≤ H → 1 ≤ N →
    |(∑ n ∈ Finset.Icc 1 N, a n) / (N : ℝ) -
      (∑ n ∈ Finset.Icc 1 N, (∑ h ∈ Finset.Icc 1 H, a (n + h)) / (H : ℝ)) / (N : ℝ)| ≤
      (2 * (H : ℝ)) / (N : ℝ)

/-- Short-interval `L¹` cancellation for even-order (`k + 1 ≥ 4`) Liouville correlations. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 1 ≤ H ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ Finset.Icc 1 N,
        |(∑ h ∈ Finset.Icc 1 H,
          (ArithmeticFunction.liouville (n + h) : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + h + g i) : ℝ)) / (H : ℝ)|) /
        (N : ℝ) ≤ ε

private lemma abs_liouville_le_one (m : ℕ) : |(ArithmeticFunction.liouville m : ℝ)| ≤ 1 := by
  by_cases hm : m = 0
  · rw [hm, ArithmeticFunction.map_zero, Int.cast_zero, abs_zero]
    norm_num
  · rw [ArithmeticFunction.liouville_apply hm]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5.H1 := by
  intro h1 h2 k hk3 hkodd g hmono hgpos
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨H, hH, N₀, hN₀⟩ := h2 k hk3 hkodd g hmono hgpos (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_gt ((4 * (H : ℝ)) / ε)
  refine ⟨max (max N₀ M) 1, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left N₀ M) (le_max_left _ _)) hN
  have hMN : M ≤ N := le_trans (le_trans (le_max_right N₀ M) (le_max_left _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let a : ℕ → ℝ := fun n =>
    (ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)
  have ha : ∀ n : ℕ, |a n| ≤ 1 := by
    intro n
    dsimp only [a]
    rw [abs_mul, Finset.abs_prod]
    have hprod : ∏ i : Fin k, |(ArithmeticFunction.liouville (n + g i) : ℝ)| ≤ 1 :=
      Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => abs_liouville_le_one _)
    have hl := abs_liouville_le_one n
    have h0 : 0 ≤ ∏ i : Fin k, |(ArithmeticFunction.liouville (n + g i) : ℝ)| :=
      Finset.prod_nonneg (fun i _ => abs_nonneg _)
    nlinarith [abs_nonneg (ArithmeticFunction.liouville n : ℝ)]
  have hdiff := h1 a ha H N hH hN1
  have havg_le :
      |(∑ n ∈ Finset.Icc 1 N, (∑ h ∈ Finset.Icc 1 H, a (n + h)) / (H : ℝ)) / (N : ℝ)| ≤
        ε / 2 := by
    rw [abs_div, abs_of_pos hN_pos]
    have hsum := Finset.abs_sum_le_sum_abs
      (fun n => (∑ h ∈ Finset.Icc 1 H, a (n + h)) / (H : ℝ)) (Finset.Icc 1 N)
    exact le_trans (div_le_div_of_nonneg_right hsum hN_pos.le) (hN₀ N hN0)
  have herr_lt : (2 * (H : ℝ)) / (N : ℝ) < ε / 2 := by
    have hMN_real : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
    have h4 : (4 * (H : ℝ)) / ε < (N : ℝ) := lt_of_lt_of_le hM hMN_real
    have hmul : 4 * (H : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h4
    rw [div_lt_iff₀ hN_pos]
    linarith
  have htri :
      |(∑ n ∈ Finset.Icc 1 N, a n) / (N : ℝ)| ≤
        |(∑ n ∈ Finset.Icc 1 N, a n) / (N : ℝ) -
          (∑ n ∈ Finset.Icc 1 N, (∑ h ∈ Finset.Icc 1 H, a (n + h)) / (H : ℝ)) / (N : ℝ)| +
        |(∑ n ∈ Finset.Icc 1 N, (∑ h ∈ Finset.Icc 1 H, a (n + h)) / (H : ℝ)) / (N : ℝ)| := by
    have hsplit : (∑ n ∈ Finset.Icc 1 N, a n) / (N : ℝ) =
        ((∑ n ∈ Finset.Icc 1 N, a n) / (N : ℝ) -
          (∑ n ∈ Finset.Icc 1 N, (∑ h ∈ Finset.Icc 1 H, a (n + h)) / (H : ℝ)) / (N : ℝ)) +
        (∑ n ∈ Finset.Icc 1 N, (∑ h ∈ Finset.Icc 1 H, a (n + h)) / (H : ℝ)) / (N : ℝ) := by ring
    conv_lhs => rw [hsplit]
    exact abs_add_le _ _
  linarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H1_R1
