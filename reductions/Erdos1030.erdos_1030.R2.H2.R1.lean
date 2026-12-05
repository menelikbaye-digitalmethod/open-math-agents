import OMAReductions.R_Erdos1030_erdos_1030_R2

-- Reduction Erdos1030.erdos_1030.R2.H2.R1 of step Erdos1030.erdos_1030.R2.H2
-- Credit: @Saschadss

/-!
# One-Sided Almost-Nonincreasing Tauberian Reduction for Diagonal Ratio Convergence (`Erdos1030.R2.H2`)

Reduces convergence of consecutive diagonal Ramsey ratios `R(k + 1, k + 1) / R(k, k)` (`R2.H2`)
to a **one-sided** Fekete almost-nonincreasing inequality without naming any candidate limit `L₂`
and without assuming any upper bound:

* `H1` (One-Sided Almost-Nonincreasing Convergence Theorem on `ℝ≥0`, standalone provable theorem):
  any nonnegative sequence `u : ℕ → ℝ` satisfying `∀ δ > 0, ∃ K, ∀ K ≤ k ≤ m, u m ≤ u k + δ`
  converges to some real limit `L`.
* `H2` (One-sided asymptotic almost-nonincreasing property of `R(k + 1, k + 1) / R(k, k)`):
  for every `δ > 0`, eventually for `k ≤ m`,
  `R(m + 1, m + 1) / R(m, m) ≤ R(k + 1, k + 1) / R(k, k) + δ`.
  Lossless: any convergent sequence is Cauchy, hence satisfies `H2`.
-/

namespace OMA.R_Erdos1030_erdos_1030_R2_H2_R1

open Filter SimpleGraph
open scoped Topology

/-- One-Sided Almost-Nonincreasing Convergence Theorem: any nonnegative real sequence `u` that
cannot increase by more than `δ` at large indices converges to a finite real limit. -/
def H1 : Prop :=
  ∀ u : ℕ → ℝ,
    (∀ k : ℕ, 0 ≤ u k) →
    (∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m → u m ≤ u k + δ) →
    ∃ L : ℝ, Tendsto u atTop (𝓝 L)

/-- One-sided Fekete almost-nonincreasing condition on consecutive diagonal Ramsey ratios. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →
    (SimpleGraph.classicalRamsey (m + 1) (m + 1) : ℝ) / (SimpleGraph.classicalRamsey m m : ℝ) ≤
      (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ) + δ

/-- Converse certifying losslessness: convergence of `R(k + 1, k + 1) / R(k, k)` implies `H2`. -/
theorem almost_noninc_of_tendsto (h : OMA.R_Erdos1030_erdos_1030_R2.H2) : H2 := by
  rcases h with ⟨L₂, hL⟩
  intro δ hδ
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨K, hK⟩ := hL (δ / 2) (half_pos hδ)
  refine ⟨K, fun k m hk hkm => ?_⟩
  have hk' := hK k hk
  have hm' := hK m (hk.trans hkm)
  rw [Real.dist_eq] at hk' hm'
  linarith [(abs_lt.mp hk').2, (abs_lt.mp hm').2, (abs_lt.mp hk').1, (abs_lt.mp hm').1]

theorem main : H1 → H2 → OMA.R_Erdos1030_erdos_1030_R2.H2 := by
  intro hConv hOneSided
  exact hConv
    (fun k =>
      (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ))
    (fun k => by positivity)
    hOneSided

end OMA.R_Erdos1030_erdos_1030_R2_H2_R1
