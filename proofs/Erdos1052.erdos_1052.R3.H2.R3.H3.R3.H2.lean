import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3
import Mathlib.Tactic

/-!
# Step Erdos1052.erdos_1052.R3.H2.R3.H3.R3.H2
Credit: @JustinFleenor
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3.H2 := by
  intro n _ _
  dsimp only
  intro hrat
  set u : ℚ := ((2 : ℚ) ^ n.factorization 2)⁻¹
  set pA : ℚ := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1)),
    (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
  set pC : ℚ := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
    (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
  have hu_pos : 0 < u := by positivity
  have hpA_ge : 1 ≤ pA := by
    refine Finset.one_le_prod fun p _ => ?_
    have hnonneg : (0 : ℚ) ≤ ((p : ℚ) ^ n.factorization p)⁻¹ := by positivity
    linarith
  have hpC_ge : 1 ≤ pC := by
    refine Finset.one_le_prod fun p _ => ?_
    have hnonneg : (0 : ℚ) ≤ ((p : ℚ) ^ n.factorization p)⁻¹ := by positivity
    linarith
  have hprod_lt : pA * pC < 2 := by nlinarith
  have hpA_lt : pA < 2 := by nlinarith
  have hpC_lt : pC < 2 := by nlinarith
  exact ⟨hprod_lt, hpA_lt, hpC_lt⟩
