import OMAReductions.R_OeisA234642_conjecture_R2
import Mathlib
/-!
# A234642, step `OeisA234642.conjecture.R2.H1`: split at `t = 2000`
* `H1`: `t ≤ 2000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `t > 2000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA234642_conjecture_R2_H1_R1

/-- The finite range. -/
def H1 : Prop := ∀ t : ℕ, 8 ≤ t → ¬ t.Prime → t ≤ 2000 →
    ∃ p q : ℕ, 5 ≤ p ∧ p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2*t

/-- The remaining range. -/
def H2 : Prop := ∀ t : ℕ, 8 ≤ t → ¬ t.Prime → 2000 < t →
    ∃ p q : ℕ, 5 ≤ p ∧ p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2*t

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2.H1 := by
  intro h1 h2 t c0 c1
  by_cases h : t ≤ 2000
  · exact h1 t c0 c1 h
  · exact h2 t c0 c1 (by omega)

end OMA.R_OeisA234642_conjecture_R2_H1_R1
