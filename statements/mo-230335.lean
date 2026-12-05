import Mathlib

/-!
If the integer coefficients of P and Q are bounded by A and B, respectively,
the mth product coefficient has absolute value at most (m+1)AB. This gives
the elementary coefficient-size bound behind the bit-complexity discussion.

Source: https://mathoverflow.net/questions/230335
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_230335

open Polynomial

theorem main : ∀ (P Q : ℤ[X]) (A B : ℤ) (m : ℕ), 0 ≤ A → 0 ≤ B →
    (∀ k, |P.coeff k| ≤ A) → (∀ k, |Q.coeff k| ≤ B) →
    |(P*Q).coeff m| ≤ ((m+1 : ℕ) : ℤ)*A*B := by sorry

end OMA.S_mo_230335