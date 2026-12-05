import OMAReductions.R_Erdos1030_erdos_1030_R1

-- Reduction Erdos1030.erdos_1030.R1.H1.R1 of step Erdos1030.erdos_1030.R1.H1
-- Credit: @Saschadss

/-!
# One-Sided Almost-Nonincreasing Tauberian Reduction for `Erdos1030.erdos_1030.R1.H1`

Reduces the two-sided Cauchy criterion for `r(k) = R(k + 1, k) / R(k, k)` (`R1.H1`) to a
**one-sided** Fekete almost-nonincreasing inequality `r(m) ≤ r(k) + δ` (`k ≤ m`), requiring no
upper bound and no absolute value:

* `H1` (One-Sided Almost-Nonincreasing Cauchy Theorem on `ℝ≥0`, standalone provable theorem):
  any nonnegative sequence `u : ℕ → ℝ` satisfying `∀ δ > 0, ∃ K, ∀ K ≤ k ≤ m, u m ≤ u k + δ`
  satisfies the full two-sided Cauchy condition `∀ ε > 0, ∃ K, ∀ k, m ≥ K, |u k - u m| < ε`.
* `H2` (Asymptotic almost-nonincreasing property of `R(k + 1, k) / R(k, k)`):
  for every `δ > 0`, eventually for `k ≤ m`, `R(m + 1, m) / R(m, m) ≤ R(k + 1, k) / R(k, k) + δ`.
  Lossless: `|a - b| < δ` immediately implies `b ≤ a + δ` (proved below in `almost_noninc_of_cauchy`).
-/

namespace OMA.R_Erdos1030_erdos_1030_R1_H1_R1

open SimpleGraph

/-- One-Sided Almost-Nonincreasing Cauchy Theorem: any nonnegative real sequence `u` that cannot
jump upward by more than `δ` at large indices is automatically a Cauchy sequence. -/
def H1 : Prop :=
  ∀ u : ℕ → ℝ,
    (∀ k : ℕ, 0 ≤ u k) →
    (∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m → u m ≤ u k + δ) →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → K ≤ m → |u k - u m| < ε

/-- One-sided Fekete almost-nonincreasing condition on consecutive off-diagonal Ramsey ratios. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →
    (SimpleGraph.classicalRamsey (m + 1) m : ℝ) / (SimpleGraph.classicalRamsey m m : ℝ) ≤
      (SimpleGraph.classicalRamsey (k + 1) k : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ) + δ

/-- Converse certifying losslessness: `R1.H1` trivially implies `H2`. -/
theorem almost_noninc_of_cauchy (h : OMA.R_Erdos1030_erdos_1030_R1.H1) : H2 := by
  intro δ hδ
  obtain ⟨K, hK⟩ := h δ hδ
  refine ⟨K, fun k m hk hkm => ?_⟩
  have habs := hK k m hk (hk.trans hkm)
  linarith [(abs_lt.mp habs).1]

theorem main : H1 → H2 → OMA.R_Erdos1030_erdos_1030_R1.H1 := by
  intro hTaub hOneSided
  exact hTaub
    (fun k => (SimpleGraph.classicalRamsey (k + 1) k : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ))
    (fun k => by positivity)
    hOneSided

end OMA.R_Erdos1030_erdos_1030_R1_H1_R1
