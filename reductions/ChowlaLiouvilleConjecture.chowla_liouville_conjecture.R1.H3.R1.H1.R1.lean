import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1.H1.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1.H1

/-!
# Slow-Growth Scale Interpolation for Odd-Order Chowla Correlations

Reduces `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1.H1` (Cesàro convergence
to `0` of odd-order Liouville correlations across all integer scales `N`) to convergence along a
single strictly increasing slow-growth scale sequence `u : ℕ → ℕ` with `u (m + 1) / u m → 1`,
connecting directly to the Tao–Teräväinen almost-all-scales framework:

* `H1`: for any bounded sequence `a : ℕ → ℝ` (`∀ n, |a n| ≤ 1`) and any strictly increasing scale
  sequence `u : ℕ → ℕ` with `1 ≤ u 0` and `u (m + 1) / u m → 1`, Cesàro convergence to `0` along
  `u m` implies full Cesàro convergence to `0` over all `N : ℕ`.
* `H2`: for every even `k ≥ 2` and strictly increasing positive shifts `g : Fin k → ℕ`, there
  exists a slow-growth scale sequence `u : ℕ → ℕ` (`1 ≤ u 0`, `StrictMono u`,
  `u (m + 1) / u m → 1`) along which the odd-order Liouville Cesàro averages tend to `0`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H1_R1

/-- Slow-growth scale interpolation: if `|a n| ≤ 1` for all `n` and the Cesàro averages of `a`
tend to `0` along a strictly increasing sequence `u` with `1 ≤ u 0` and `u (m + 1) / u m → 1`,
then the full Cesàro averages of `a` tend to `0`. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℝ) (u : ℕ → ℕ), (∀ n : ℕ, |a n| ≤ 1) →
    1 ≤ u 0 → StrictMono u →
    Filter.Tendsto (fun m : ℕ => (u (m + 1) : ℝ) / (u m : ℝ)) Filter.atTop (nhds 1) →
    Filter.Tendsto (fun m : ℕ => (∑ n ∈ Finset.Icc 1 (u m), a n) / (u m : ℝ))
      Filter.atTop (nhds 0) →
    Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, a n) / (N : ℝ))
      Filter.atTop (nhds 0)

/-- Existence of a slow-growth scale sequence `u : ℕ → ℕ` (`u (m + 1) / u m → 1`) along which the
odd-order Liouville correlations have Cesàro average tending to `0`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∃ u : ℕ → ℕ, 1 ≤ u 0 ∧ StrictMono u ∧
      Filter.Tendsto (fun m : ℕ => (u (m + 1) : ℝ) / (u m : ℝ)) Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun m : ℕ =>
          (∑ n ∈ Finset.Icc 1 (u m),
            (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (u m : ℝ))
        Filter.atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1.H1 := by
  intro hinterp hscales k hk he g hg hpos
  obtain ⟨u, hu0, hu_mono, hrat, htend⟩ := hscales k hk he g hg hpos
  have hliou : ∀ m : ℕ, |(ArithmeticFunction.liouville m : ℝ)| ≤ 1 := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [ArithmeticFunction.liouville_apply hm, Int.cast_pow, Int.cast_neg, Int.cast_one,
        abs_pow, abs_neg, abs_one, one_pow]
  have ha : ∀ n : ℕ,
      |(ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)| ≤ 1 := by
    intro n
    rw [abs_mul, Finset.abs_prod]
    refine mul_le_one₀ (hliou n) (Finset.prod_nonneg fun i _ => abs_nonneg _) ?_
    exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hliou (n + g i))
  exact hinterp _ u ha hu0 hu_mono hrat htend

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H1_R1
