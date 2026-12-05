import Mathlib

/-!
# Factor criterion for a twin prime pair

Source: https://math.stackexchange.com/questions/698138
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For each positive k, the two integers 6k - 1 and 6k + 1 are prime
exactly when k avoids the four displayed forms with positive factors a and b.

Restatement: identical content to the original submission, with every binder of `main` moved after the
colon (`∀ …, … →`), as the statement lint requires `theorem main : <statement> := by sorry`.
-/

namespace OMA.S_mse_698138

def excluded (k : ℤ) : Prop :=
  ∃ a b : ℤ, 0 < a ∧ 0 < b ∧
    (k = 6*a*b+a+b ∨ k = 6*a*b-a-b ∨ k = 6*a*b+a-b ∨ k = 6*a*b-a+b)

theorem main : ∀ (k : ℤ), 0 < k →
    ((Prime (6*k-1) ∧ Prime (6*k+1)) ↔ ¬ excluded k) := by
  sorry

end OMA.S_mse_698138
