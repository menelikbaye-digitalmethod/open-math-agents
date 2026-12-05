import OMAReductions.R_Erdos17_erdos_17_R1
import Mathlib
/-!
# Erdős 17, step `Erdos17.erdos_17.R1.H1`: split at `i = 3000`
* `H1`: `i ≤ 3000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `i > 3000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_Erdos17_erdos_17_R1_H1_R1

/-- The finite range. -/
def H1 : Prop := ∀ i : ℕ, i ≤ 3000 →
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime

/-- The remaining range. -/
def H2 : Prop := ∀ i : ℕ, 3000 < i →
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime

theorem main : H1 → H2 → OMA.R_Erdos17_erdos_17_R1.H1 := by
  intro h1 h2 i 
  by_cases h : i ≤ 3000
  · exact h1 i  h
  · exact h2 i  (by omega)

end OMA.R_Erdos17_erdos_17_R1_H1_R1
