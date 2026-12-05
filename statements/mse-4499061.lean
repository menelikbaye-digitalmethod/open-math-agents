import Mathlib

/-!
# The difference of the two even perfect number factors

Source: https://math.stackexchange.com/questions/4499061
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For an odd prime exponent p, the difference between 2^p - 1
and 2^(p-1) is the product of the two factors displayed in the
question. They differ by two and are coprime.
-/

namespace OMA.S_mse_4499061

theorem main : ∀ (p : ℕ) (hp : p.Prime) (h₂ : p ≠ 2),
    let a : ℕ := 2^((p-1)/2)+1
    let b : ℕ := 2^((p-1)/2)-1
    (2^p-1)-2^(p-1) = a*b ∧ a-b = 2 ∧ a.Coprime b := by
  sorry

end OMA.S_mse_4499061
