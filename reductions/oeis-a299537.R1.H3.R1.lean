import OMAReductions.R_oeis_a299537_R1
import Mathlib
/-!
# A299537, step `oeis-a299537.R1.H3`: split at `n = 1000`
* `H1`: `n ≤ 1000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 1000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a299537_R1_H3_R1
open OMA.S_oeis_a299537
/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ 4 ∣ n → n ≤ 1000 →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧
    (IsPow4 (2 * x) ∨ IsPow4 (2 * y)) ∧ IsPow4 (2 * (x + 3 * y))

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ 4 ∣ n → 1000 < n →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧
    (IsPow4 (2 * x) ∨ IsPow4 (2 * y)) ∧ IsPow4 (2 * (x + 3 * y))

theorem main : H1 → H2 → OMA.R_oeis_a299537_R1.H3 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 1000
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a299537_R1_H3_R1
