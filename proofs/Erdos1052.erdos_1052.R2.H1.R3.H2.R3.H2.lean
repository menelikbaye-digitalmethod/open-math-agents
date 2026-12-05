import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3.H2 := by
  classical
  intro n hn _h4 R U _hUR hqpr Y hY hge w
  have homit : ∏ q ∈ R \ U, (1 + 1 / (q : ℚ) ^ n.factorization q) ≤
      1 + 3 / (2 * (Y : ℚ) - 3) :=
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3.omitted_product hY fun q hq =>
      ⟨(hqpr q hq).1, by have := (hqpr q hq).2.1; omega, (hqpr q hq).2.2, hge q hq⟩
  refine ⟨homit, ?_⟩
  have hsub : R \ U ⊆ n.primeFactors :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hsplit : w * ∏ q ∈ R \ U, (1 + 1 / (q : ℚ) ^ n.factorization q) = 2 := by
    dsimp [w]
    rw [Finset.prod_sdiff hsub]
    exact OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn
  have hw_nn : 0 ≤ w := Finset.prod_nonneg fun p _ => by positivity
  calc (2 : ℚ)
      = w * ∏ q ∈ R \ U, (1 + 1 / (q : ℚ) ^ n.factorization q) := hsplit.symm
    _ ≤ w * (1 + 3 / (2 * (Y : ℚ) - 3)) := mul_le_mul_of_nonneg_left homit hw_nn
