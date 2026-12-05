import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1
import Mathlib
/-!
# Erdős 11, step `Erdos11.erdos_11.variants.not_four_dvd.R1.H2`: split at `n = 1000`
* `H1`: `n ≤ 1000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 1000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n % 4 = 2 → n ≤ 1000 →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, n % 4 = 2 → 1000 < n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1.H2 := by
  intro h1 h2 n c0
  by_cases h : n ≤ 1000
  · exact h1 n c0 h
  · exact h2 n c0 (by omega)

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1
