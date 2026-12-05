import OMAReductions.R_OeisA5153_conjecture_R1
import Mathlib
/-!
# A5153 conjecture, step `OeisA5153.conjecture.R1.H2`: split at `n = 4310`
* `H1`: `n ≤ 4310`. Every odd `n ≤ 4310` except `1719` has a prime `n - 2^k` or `n - 3·2^(k+1)`,
  contradicting the hypothesis; `1719 = 1699 + 20` with `20` practical.
* `H2`: `n > 4310` (the open core; the next exception is `4311`).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA5153_conjecture_R1_H2_R2

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n →
    (∀ k : ℕ, ¬ (n - 2 ^ k).Prime ∧ ¬ (n - 3 * 2 ^ (k + 1)).Prime) → n ≤ 4310 →
    ∃ p q : ℕ, p.Prime ∧ OeisA5153.A q ∧ n = p + q

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n →
    (∀ k : ℕ, ¬ (n - 2 ^ k).Prime ∧ ¬ (n - 3 * 2 ^ (k + 1)).Prime) → 4310 < n →
    ∃ p q : ℕ, p.Prime ∧ OeisA5153.A q ∧ n = p + q

theorem main : H1 → H2 → OMA.R_OeisA5153_conjecture_R1.H2 := by
  intro h1 h2 n c0 c1 c2
  by_cases h : n ≤ 4310
  · exact h1 n c0 c1 c2 h
  · exact h2 n c0 c1 c2 (by omega)

end OMA.R_OeisA5153_conjecture_R1_H2_R2
