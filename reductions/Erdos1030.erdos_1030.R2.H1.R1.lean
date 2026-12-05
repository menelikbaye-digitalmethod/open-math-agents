import OMAReductions.R_Erdos1030_erdos_1030_R2

-- Reduction Erdos1030.erdos_1030.R2.H1.R1 of step Erdos1030.erdos_1030.R2.H1
-- Credit: @Saschadss

/-!
# Log-Convexity / Log-Concavity Half-Step Squeeze Reduction for `Erdos1030.erdos_1030.R2.H1`

Splits geometric-mean balance `(R(k + 1, k + 1) * R(k, k)) / R(k + 1, k)^2 → 1` (`R2.H1`) into
two opposite one-sided extremal graph theory problems:

* `H1` (Asymptotic discrete log-convexity): eventually
  `(1 - ε) * R(k + 1, k)^2 ≤ R(k + 1, k + 1) * R(k, k)` (requires lower bounds on diagonal
  Ramsey numbers / upper bounds on off-diagonal `R(k + 1, k)`).
* `H2` (Asymptotic discrete log-concavity): eventually
  `R(k + 1, k + 1) * R(k, k) ≤ (1 + ε) * R(k + 1, k)^2` (requires upper bounds on diagonal
  Ramsey numbers / lower bounds on off-diagonal `R(k + 1, k)`).

Inside `main`, we prove `0 < R(k + 1, k)` for `k ≥ 2` via `lt_classicalRamsey_of_cliqueFree` on
`Fin 1` and squeeze the ratio to `1`. Both `H1` and `H2` are necessary (`R2.H1 ↔ H1 ∧ H2`).
-/

namespace OMA.R_Erdos1030_erdos_1030_R2_H1_R1

open Filter SimpleGraph
open scoped Topology

/-- Asymptotic discrete log-convexity of the diagonal-to-off-diagonal Ramsey step. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    (1 - ε) * (SimpleGraph.classicalRamsey (k + 1) k : ℝ) ^ 2 ≤
      (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ)

/-- Asymptotic discrete log-concavity of the diagonal-to-off-diagonal Ramsey step. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ) ≤
      (1 + ε) * (SimpleGraph.classicalRamsey (k + 1) k : ℝ) ^ 2

lemma offdiag_ramsey_pos {k : ℕ} (hk : 2 ≤ k) : 0 < SimpleGraph.classicalRamsey (k + 1) k := by
  have hlt : 1 < SimpleGraph.classicalRamsey (k + 1) k := by
    apply OMA.R_Erdos1030_erdos_1030_R2.lt_classicalRamsey_of_cliqueFree
    refine ⟨(⊥ : SimpleGraph (Fin 1)), ?_, ?_⟩
    · intro S hS
      have hle : S.card ≤ 1 := by
        simpa using Finset.card_le_univ S
      have heq := hS.2
      omega
    · intro S hS
      have hle : S.card ≤ 1 := by
        simpa using Finset.card_le_univ S
      have heq := hS.2
      omega
  omega

theorem main : H1 → H2 → OMA.R_Erdos1030_erdos_1030_R2.H1 := by
  intro hLower hUpper
  unfold OMA.R_Erdos1030_erdos_1030_R2.H1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hLower (ε / 2) (half_pos hε))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hUpper (ε / 2) (half_pos hε))
  refine ⟨max (max K₁ K₂) 2, fun k hk => ?_⟩
  have hkK₁ : K₁ ≤ k := le_trans (le_trans (le_max_left K₁ K₂) (le_max_left _ 2)) hk
  have hkK₂ : K₂ ≤ k := le_trans (le_trans (le_max_right K₁ K₂) (le_max_left _ 2)) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right _ 2) hk
  have hpos_nat : 0 < SimpleGraph.classicalRamsey (k + 1) k := offdiag_ramsey_pos hk2
  have hsq_pos : (0 : ℝ) < (SimpleGraph.classicalRamsey (k + 1) k : ℝ) ^ 2 := by positivity
  have hlo : 1 - ε / 2 ≤
      ((SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) *
        (SimpleGraph.classicalRamsey k k : ℝ)) /
        (SimpleGraph.classicalRamsey (k + 1) k : ℝ) ^ 2 :=
    (le_div_iff₀ hsq_pos).mpr (hK₁ k hkK₁)
  have hhi :
      ((SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) *
        (SimpleGraph.classicalRamsey k k : ℝ)) /
        (SimpleGraph.classicalRamsey (k + 1) k : ℝ) ^ 2 ≤ 1 + ε / 2 :=
    (div_le_iff₀ hsq_pos).mpr (hK₂ k hkK₂)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_Erdos1030_erdos_1030_R2_H1_R1
