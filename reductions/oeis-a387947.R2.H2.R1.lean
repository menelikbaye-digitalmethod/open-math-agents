import OMAReductions.R_oeis_a387947_R2
import Mathlib
/-!
# A387947, step `oeis-a387947.R2.H2` (even `n`): split at `n = 3000`
* `H1`: `n ≤ 3000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 3000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a387947_R2_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 100 < n → Even n → (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) → n ≤ 3000 →
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → Even n → (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) → 3000 < n →
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2

theorem main : H1 → H2 → OMA.R_oeis_a387947_R2.H2 := by
  intro h1 h2 n c0 c1 c2
  by_cases h : n ≤ 3000
  · exact h1 n c0 c1 c2 h
  · exact h2 n c0 c1 c2 (by omega)

end OMA.R_oeis_a387947_R2_H2_R1
