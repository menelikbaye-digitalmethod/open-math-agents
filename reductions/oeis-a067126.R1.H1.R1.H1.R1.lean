import OMAReductions.R_oeis_a067126_R1_H1_R1
import Mathlib
/-!
# A067126, step `oeis-a067126.R1.H1.R1.H1`: split at `p = 1000`
* `H1`: `p ≤ 1000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `p > 1000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a067126_R1_H1_R1_H1_R1

/-- The finite range. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 3 < p → p ≤ 1000 →
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) + 1 < q ∧ q < p ^ 2

/-- The remaining range. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 3 < p → 1000 < p →
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) + 1 < q ∧ q < p ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a067126_R1_H1_R1.H1 := by
  intro h1 h2 p c0 c1
  by_cases h : p ≤ 1000
  · exact h1 p c0 c1 h
  · exact h2 p c0 c1 (by omega)

end OMA.R_oeis_a067126_R1_H1_R1_H1_R1
