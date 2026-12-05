import Mathlib

/-!
# Conjugation invariance of traces of powers

The question discusses traces of powers as conjugation-invariant polynomial
functions. We verify that the trace of the power A^k is unchanged by
conjugation with rational matrices P and Q satisfying QP = I.

Source: https://mathoverflow.net/questions/429995
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_429995

theorem main : ∀ n : ℕ, ∀ A P Q : Matrix (Fin n) (Fin n) ℚ,
    Q * P = 1 → ∀ k : ℕ, Matrix.trace (P * A^k * Q) = Matrix.trace (A^k) := by sorry

end OMA.S_mo_429995