import OMAReductions.R_oeis_a387947_R1_H2_R1
import Mathlib
/-!
# A387947, step `oeis-a387947.R1.H2.R1.H1`: split at `p = 2000`
* `H1`: `p ≤ 2000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `p > 2000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a387947_R1_H2_R1_H1_R1

/-- The finite range. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 2 < p → 100 < 2 * p → p ≤ 2000 →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2

/-- The remaining range. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2 < p → 100 < 2 * p → 2000 < p →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2

theorem main : H1 → H2 → OMA.R_oeis_a387947_R1_H2_R1.H1 := by
  intro h1 h2 p c0 c1 c2
  by_cases h : p ≤ 2000
  · exact h1 p c0 c1 c2 h
  · exact h2 p c0 c1 c2 (by omega)

end OMA.R_oeis_a387947_R1_H2_R1_H1_R1
