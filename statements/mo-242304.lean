import Mathlib

/-!
# Size bounds from distinct coefficient rows and columns
The question considers bivariate F₂ polynomials with distinct coefficient
polynomials in both directions. Encoding coefficients as an m by n Boolean
matrix, distinct rows and columns imply m ≤ 2ⁿ and n ≤ 2ᵐ respectively.

Source: https://mathoverflow.net/questions/242304
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_242304

theorem main : ∀ (m n : ℕ) (M : Fin m → Fin n → Bool),
    Function.Injective M → Function.Injective (fun j i => M i j) →
      m ≤ 2^n ∧ n ≤ 2^m := by sorry

end OMA.S_mo_242304